import { atom, read, update } from 'claude-code'
import type { EngineInterface, Register } from 'claude-code'

import type { CardRow, Decision, Notice, Snapshot, Tab } from '../types'
import {
  INTENT_LOG,
  cleanError,
  join,
  parentOf,
  relativeTo,
  resolvePath,
} from './format'

const PANE = 'decisions'
const POLL_MS = 4000
const SEARCH_DEPTH = 4
// Two pulses, then a hold. These theme backgrounds keep text readable in light and dark themes.
const SKIPPED_DIRS = new Set([
  'node_modules',
  'dist',
  'build',
  'out',
  'target',
  'coverage',
  'venv',
  '__pycache__',
])

const projects = atom({ plugin: 'specgen-claude-code', key: 'projects' } as const, [])
const project = atom({ plugin: 'specgen-claude-code', key: 'project' } as const, null)
const snapshot = atom({ plugin: 'specgen-claude-code', key: 'snapshot' } as const, null)
const tab = atom({ plugin: 'specgen-claude-code', key: 'tab' } as const, 'intent')
const choices = atom({ plugin: 'specgen-claude-code', key: 'choices' } as const, {})
const busy = atom({ plugin: 'specgen-claude-code', key: 'busy' } as const, null)
const notice = atom({ plugin: 'specgen-claude-code', key: 'notice' } as const, null)

const busyRef = { plugin: 'specgen-claude-code', key: 'busy' } as const

// What the last load saw on disk, the load in flight, and whether a poll runs.
// A hot reload starts these over, which costs one extra load.
let signature: string | null = null
let loading: Promise<void> | null = null
let isPolling = false
type SpecgenRun = { isOk: true; stdout: string; warning: string } | { isOk: false; error: string }

// Prefer the project's installation, then the checkout's CLI, then PATH.
async function specgenCommand($: EngineInterface, dir: string): Promise<string[]> {
  const local = join(dir, 'node_modules/.bin/specgen')
  if (await $.fs.exists(local)) return [local]
  for (let ancestor = dir; ; ancestor = parentOf(ancestor)) {
    const source = join(ancestor, 'specgen/src/cli/specgen.ts')
    const tsx = join(ancestor, 'specgen/node_modules/.bin/tsx')
    if ((await $.fs.exists(source)) && (await $.fs.exists(tsx))) return [tsx, source]
    const built = join(ancestor, 'specgen/dist/cli/specgen.js')
    if (await $.fs.exists(built)) return ['node', built]
    if (ancestor === '/') break
  }

  return ['specgen']
}

async function runSpecgen($: EngineInterface, dir: string, args: string[]): Promise<SpecgenRun> {
  const command = await specgenCommand($, dir)
  try {
    const ran = await $.process.run([...command, ...args], { cwd: dir, timeoutMs: 120_000 })
    if (ran.exitCode === 0) {
      if (ran.isStdoutTruncated) {
        return {
          isOk: false,
          error:
            'specgen output was truncated; the command completed but its response is incomplete.',
        }
      }
      const warning = [
        ran.stderr.trim(),
        ...(ran.isStderrTruncated
          ? ['specgen warnings were truncated; review the complete CLI warnings.']
          : []),
      ]
        .filter((text) => text !== '')
        .join('\n')

      return { isOk: true, stdout: ran.stdout, warning }
    }

    return { isOk: false, error: cleanError(ran.stderr.trim() === '' ? ran.stdout : ran.stderr) }
  } catch (error) {
    return { isOk: false, error: `Could not run ${command.join(' ')}: ${String(error)}` }
  }
}

async function isProject($: EngineInterface, dir: string): Promise<boolean> {
  return $.fs.exists(join(dir, INTENT_LOG))
}

// The project the session runs inside, or else every project a few folders
// below the session root, nearest first.
async function findProjects($: EngineInterface, root: string): Promise<string[]> {
  for (let dir = root; ; dir = parentOf(dir)) {
    if (await isProject($, dir)) return [dir]
    if (dir === '/') break
  }

  const found: { dir: string; depth: number }[] = []
  let frontier = [root]
  for (let depth = 1; depth <= SEARCH_DEPTH && frontier.length > 0; depth += 1) {
    const children = (await Promise.all(frontier.map((dir) => listDirs($, dir)))).flat()
    const marks = await Promise.all(children.map((dir) => isProject($, dir)))
    frontier = children.filter((dir, index) => !marks[index])
    children.forEach((dir, index) => {
      if (marks[index]) found.push({ dir, depth })
    })
  }

  return found
    .sort((a, b) => a.depth - b.depth || a.dir.localeCompare(b.dir))
    .map((entry) => entry.dir)
}

async function runCommand($: EngineInterface, dir: string, args: string[]): Promise<SpecgenRun> {
  return runSpecgen($, dir, [...args, '--project', '.', '--json'])
}

// Check the claim the person saw before recording a decision on the current log.
function decisionArgs(
  cards: { id: string; claim: string }[],
  outcome: '--accept' | '--reject',
): string[] {
  return cards.length === 0
    ? []
    : [
        outcome,
        ...cards.map((card) => card.id),
        ...cards.flatMap((card) => ['--claim', `${card.id}=${card.claim}`]),
      ]
}

type WorkflowEnvelope = {
  result: {
    workflow: {
      intentSnapshot: { cards: SnapshotCard[] }
    }
  }
}

async function listDirs($: EngineInterface, dir: string): Promise<string[]> {
  const entries = await $.fs.list(dir).catch(() => [])

  return entries
    .filter(
      (entry) =>
        entry.kind === 'dir' && !entry.name.startsWith('.') && !SKIPPED_DIRS.has(entry.name),
    )
    .map((entry) => join(dir, entry.name))
}

type SnapshotCard = {
  id: string
  slug: string
  claim: string
  decision: string
  blockedBy?: unknown
}

async function loadIntent(
  $: EngineInterface,
  dir: string,
): Promise<
  Pick<Snapshot, 'intent' | 'intentError' | 'acceptedCount' | 'cards' | 'trustedBoundaries'>
> {
  if (!(await $.fs.exists(join(dir, INTENT_LOG)))) {
    return {
      intent: [],
      intentError: `This project has no intent log at ${INTENT_LOG}.`,
      acceptedCount: 0,
      cards: [],
      trustedBoundaries: [],
    }
  }
  const ran = await runCommand($, dir, ['report', '--status', '--intent-only'])
  if (!ran.isOk) {
    return {
      intent: [],
      intentError: ran.error,
      acceptedCount: 0,
      cards: [],
      trustedBoundaries: [],
    }
  }

  const { cards } = (JSON.parse(ran.stdout) as WorkflowEnvelope).result.workflow.intentSnapshot
  const rows = cards.map((card) => ({
    id: card.id,
    slug: card.slug,
    claim: card.claim,
    decision: card.decision,
    blockedBy: typeof card.blockedBy === 'string' ? card.blockedBy : null,
  }))

  return {
    intent: rows.filter((card) => card.decision === 'pending'),
    intentError: null,
    acceptedCount: rows.filter((card) => card.decision === 'accepted').length,
    cards: rows,
    trustedBoundaries: await loadTrustedBoundaries($, dir),
  }
}

// Specgen's status output leaves out the trusted boundaries, so read them from the log.
async function loadTrustedBoundaries($: EngineInterface, dir: string): Promise<string[]> {
  try {
    const log = JSON.parse(await $.fs.read(join(dir, INTENT_LOG))) as {
      trustedBoundaries?: unknown
    }

    return Array.isArray(log.trustedBoundaries)
      ? [...new Set(log.trustedBoundaries.map(String))]
      : []
  } catch {
    return []
  }
}

// Reload when the intent log changes.
async function changeSignature($: EngineInterface, dir: string): Promise<string> {
  const log = await $.fs.stat(join(dir, INTENT_LOG)).catch(() => undefined)
  return String(log?.mtimeMs ?? 0)
}

async function rememberKey($: EngineInterface): Promise<string> {
  return `project:${await $.session.root()}`
}

async function load($: EngineInterface, shouldDiscover: boolean): Promise<void> {
  let list = await read($, projects)
  if (shouldDiscover || list.length === 0) {
    const found = await findProjects($, await $.session.root())
    const held = await read($, project)
    list = held !== null && !found.includes(held) ? [...found, held] : found
    await update($, projects, () => list)
  }

  let chosen = await read($, project)
  if (chosen === null || !list.includes(chosen)) {
    const remembered = await $.store.get(await rememberKey($))
    chosen =
      typeof remembered === 'string' && list.includes(remembered) ? remembered : (list[0] ?? null)
    await update($, project, () => chosen)
  }
  if (chosen === null) {
    await update($, snapshot, () => null)

    return
  }

  // A write during the CLI calls must remain visible to the next poll.
  const loadedSignature = await changeSignature($, chosen)
  const intent = await loadIntent($, chosen)
  if ((await read($, project)) !== chosen) return
  const loaded: Snapshot = {
    project: chosen,
    ...intent,
  }
  signature = loadedSignature
  // Picks belong to the cards they were made on. Drop them before publishing
  // a fresh snapshot.
  await update($, choices, () => ({}))
  await update($, snapshot, () => loaded)

}

// One load at a time; a request during a load waits for it and runs again.
async function reload($: EngineInterface, shouldDiscover = false): Promise<void> {
  while (loading !== null) await loading.catch(() => undefined)
  loading = load($, shouldDiscover)
  try {
    await loading
  } finally {
    loading = null
  }
}

// Runs one action at a time: a press while another runs does nothing.
async function act(
  $: EngineInterface,
  label: string,
  work: () => Promise<Notice | null>,
): Promise<void> {
  const held = await $.state.get(busyRef)
  if (held.value !== undefined && held.value !== null) return
  const claimed = await $.state.set(busyRef, label, { ifVersion: held.version })
  if (!claimed.isSet) return
  await update($, notice, () => null)
  try {
    const result = await work()
    await update($, notice, () => result)
  } catch (error) {
    await update($, notice, () => ({ kind: 'error', text: String(error) }))
  } finally {
    await update($, busy, () => null)
  }
}

// Tells the model what the person decided here, and leaves a transcript line.
async function record(
  $: EngineInterface,
  line: string,
  detail: string,
  warning = '',
): Promise<void> {
  $.ui.log(`specgen: ${line}`)
  if (warning !== '') $.ui.log(warning)
  const text = `[specgen decision pane] The user ${line}. ${detail}${warning === '' ? '' : `\n${warning}`}`
  await $.session
    .append({
      message: {
        type: 'user',
        content: [{ type: 'text', text }],
      },
    })
    .catch(() => undefined)
}

function decisionNotice(text: string, warning: string): Notice {
  return warning === '' ? { kind: 'info', text } : { kind: 'warning', text: `${text}\n${warning}` }
}

async function runCardDecision(
  $: EngineInterface,
  snap: Snapshot,
  card: CardRow,
  outcome: 'accepted' | 'rejected',
): Promise<SpecgenRun> {
  return runCommand($, snap.project, [
    'review',
    ...decisionArgs([card], outcome === 'accepted' ? '--accept' : '--reject'),
  ])
}

async function where($: EngineInterface, snap: Snapshot): Promise<string> {
  return relativeTo(await $.session.root(), snap.project)
}

const OUTCOME: Record<Decision, string> = {
  accept: 'accepted',
  edit: 'edited (pending)',
  reject: 'rejected',
}

const PICKS: { pick: Decision; label: string }[] = [
  { pick: 'accept', label: 'Accept' },
  { pick: 'edit', label: 'Edit' },
  { pick: 'reject', label: 'Reject' },
]

// Choosing the picked option again clears it, which leaves the card as it is.
// An accepted card starts on Accept, so choosing Accept clears its pick too.
async function choose($: EngineInterface, card: CardRow, pick: Decision) {
  await update($, choices, (held) =>
    held[card.id]?.pick === pick || (pick === 'accept' && card.decision === 'accepted')
      ? Object.fromEntries(Object.entries(held).filter(([id]) => id !== card.id))
      : { ...held, [card.id]: { pick, claim: held[card.id]?.claim ?? card.claim } },
  )
}

async function typeClaim($: EngineInterface, id: string, claim: string) {
  await update($, choices, (held) =>
    held[id] === undefined ? held : { ...held, [id]: { ...held[id], claim } },
  )
}

// Records every pick, one card after another. A failure stops there and keeps
// the picks that were not applied.
async function applyChoices($: EngineInterface, snap: Snapshot) {
  const held = await read($, choices)
  const picks = snap.cards.flatMap((card) => {
    const choice = held[card.id]

    return choice === undefined ? [] : [{ card, choice }]
  })
  if (picks.length === 0) return
  await act($, `Applying ${picks.length} decision${picks.length === 1 ? '' : 's'}…`, async () => {
    const where = relativeTo(await $.session.root(), snap.project)
    const done: string[] = []
    const warnings: string[] = []
    for (const [index, { card, choice }] of picks.entries()) {
      let ran: SpecgenRun
      let line: string
      let detail: string
      if (choice.pick === 'edit') {
        const claim = choice.claim.trim()
        if (claim === '' || claim === card.claim) {
          done.push(`${card.slug} unchanged`)
          continue
        }
        ran = await runCommand($, snap.project, [
          'review', '--edit', `${card.id}=${claim}`, '--claim', `${card.id}=${card.claim}`,
        ])
        line = `edited intent card ${card.slug} (${card.id}) in ${where}`
        detail = `It is pending again with the claim: ${claim}`
      } else if (choice.pick === 'accept') {
        ran = await runCardDecision($, snap, card, 'accepted')
        line = `approved behavior claim ${card.slug} (${card.id}) in ${where}`
        detail = `Its claim: ${card.claim}`
      } else {
        ran = await runCardDecision($, snap, card, 'rejected')
        line = `rejected intent card ${card.slug} (${card.id}) in ${where}`
        detail = `specgen deleted it from the intent log. Its claim was: ${card.claim}`
      }
      if (!ran.isOk) {
        await reload($)
        const left = picks.slice(index + 1).map((item) => item.card.slug)
        const kept = Object.fromEntries(
          picks.slice(index).map((item) => [item.card.id, item.choice]),
        )
        await update($, choices, () => kept)

        return {
          kind: 'error',
          text:
            `${card.slug}: ${ran.error}` +
            (done.length > 0 ? `\nAlready applied: ${done.join(', ')}.` : '') +
            (left.length > 0 ? `\nNot applied: ${left.join(', ')}.` : ''),
        }
      }
      await record($, line, detail, ran.warning)
      if (ran.warning !== '') warnings.push(ran.warning)
      done.push(`${card.slug} ${OUTCOME[choice.pick]}`)
    }
    await reload($)

    return decisionNotice(`Applied: ${done.join('; ')}.`, warnings.join('\n'))
  })
}

// Record intent decisions from the current behavior review. Models need no certificate.
async function refresh($: EngineInterface) {
  await act($, 'Refreshing…', async () => {
    await reload($, true)

    return null
  })
}

async function chooseProject($: EngineInterface, chosen: string) {
  await update($, snapshot, () => null)
  await update($, choices, () => ({}))
  await update($, project, () => chosen)
  await $.store.set(await rememberKey($), chosen)
  await act($, 'Loading…', async () => {
    await reload($)

    return null
  })
}

async function showTab($: EngineInterface, next: Tab) {
  await update($, tab, () => next)
}

async function poll($: EngineInterface) {
  if (isPolling) return
  isPolling = true
  try {
    const isOpen = (await $.ui.panes()).some((pane) => pane.id === PANE)
    const chosen = await read($, project)
    const working = await read($, busy)
    if (!isOpen || chosen === null || working !== null) return
    if ((await changeSignature($, chosen)) !== signature) await reload($)
  } finally {
    isPolling = false
  }
}

async function openPane($: EngineInterface, root: string, arg: string): Promise<string> {
  if (arg !== '') {
    const chosen = resolvePath(root, arg)
    if (!(await isProject($, chosen))) {
      return `${arg} is not a specgen project: it has no ${INTENT_LOG}.`
    }
    await update($, projects, (list) => (list.includes(chosen) ? list : [...list, chosen]))
    await update($, snapshot, () => null)
    await update($, choices, () => ({}))
    await update($, project, () => chosen)
    await $.store.set(await rememberKey($), chosen)
  }
  await $.ui.open({ id: PANE, title: 'Specgen', focus: true })
  await act($, 'Loading…', async () => {
    await reload($, arg === '')

    return null
  })

  const snap = await read($, snapshot)
  if (snap === null)
    return `No specgen project found under ${root}. Try /specgen-pane <project dir>.`

  return (
    `Specgen pane: ${snap.intent.length} intent ` +
    `question(s) in ${relativeTo(root, snap.project)}. ` +
    `${snap.cards.length} cards, ${snap.trustedBoundaries.length} trusted boundaries.`
  )
}

export const register: Register = (on) => {
  on('session.start', async ($, e, next) => {
    await $.command.register({
      name: 'specgen-pane',
      description: 'Show intent cards and trusted boundaries, and decide pending behavior',
      argumentHint: '[project dir]',
    })
    $.clock.every(POLL_MS, () => void poll($))

    return next(e)
  })

  on('command.run', { command: 'specgen-pane' }, async ($, e) => ({
    text: await openPane($, await $.session.root(), e.args.trim()),
  }))

  on('ui.render', { component: 'Pane', requestId: PANE }, async ($, e) => {
    const ui = $.ui.resolve(e)
    const { Box, Text, Button } = ui
    const Input = 'Input' in ui ? ui.Input : undefined
    const Select = 'Select' in ui ? ui.Select : undefined

    const [list, chosen, snap, shown, picks, working, note, root] =
      await Promise.all([
        read($, projects),
        read($, project),
        read($, snapshot),
        read($, tab),
        read($, choices),
        read($, busy),
        read($, notice),
        $.session.root(),
      ])

    const intentCount = snap?.intent.length ?? 0
    const cardCount = snap?.cards.length ?? 0
    const boundaryCount = snap?.trustedBoundaries.length ?? 0
    // Hotkeys would take letters typed into the claim field.
    const isTyping = shown === 'intent' && Object.values(picks).some(({ pick }) => pick === 'edit')
    const keyed = (hotkey: string) => (isTyping ? {} : { hotkey })

    const header = (
      <Box flexDirection="row" flexWrap="wrap" columnGap={2}>
        <Button
          key="tab-intent"
          {...keyed('i')}
          plain
          dimColor={shown !== 'intent'}
          label={`Review intent cards (${cardCount})`}
          onPress={() => showTab($, 'intent')}
        />
        <Button
          key="tab-boundaries"
          {...keyed('t')}
          plain
          dimColor={shown !== 'boundaries'}
          label={`Trusted boundaries (${boundaryCount})`}
          onPress={() => showTab($, 'boundaries')}
        />
        <Button
          key="refresh"
          {...keyed('r')}
          plain
          dimColor
          label="Refresh"
          onPress={() => refresh($)}
        />
      </Box>
    )

    const projectLine =
      list.length > 1 && chosen !== null && Select !== undefined ? (
        <Select
          key="project"
          label="Project: "
          value={chosen}
          options={list.map((dir) => ({ value: dir, label: relativeTo(root, dir) }))}
          onSelect={(value) => chooseProject($, value)}
        />
      ) : chosen !== null ? (
        <Text dimColor>{`Project: ${relativeTo(root, chosen)}`}</Text>
      ) : null

    const status =
      working !== null ? (
        <Text color="yellow">{working}</Text>
      ) : note !== null ? (
        <Text color={note.kind === 'error' ? 'red' : note.kind === 'warning' ? 'yellow' : 'green'}>
          {note.text}
        </Text>
      ) : null

    const intentBody = (snap: Snapshot) => {
      if (snap.intentError !== null) return <Text color="red">{snap.intentError}</Text>
      if (cardCount === 0) return <Text>This project has no intent cards.</Text>
      const picked = snap.cards.filter((card) => picks[card.id] !== undefined).length
      const notExpressible = snap.cards.filter((card) => card.blockedBy !== null).length

      return (
        <Box flexDirection="column" rowGap={1}>
          <Text dimColor>
            {`${cardCount} ${cardCount === 1 ? 'card' : 'cards'} (${snap.acceptedCount} accepted, ${intentCount} pending, ${notExpressible} not expressible)`}
          </Text>
          {snap.cards.map((card) => {
            const choice = picks[card.id]
            const isAccepted = card.decision === 'accepted'
            // An accepted card starts on Accept; a pending one has no pick yet.
            const current = choice?.pick ?? (isAccepted ? 'accept' : undefined)

            return (
              <Box
                key={`card:${card.id}`}
                flexDirection="column"
              >
                <Box flexDirection="row" columnGap={2}>
                  <Text bold>{card.slug}</Text>
                  <Text dimColor>{card.decision}</Text>
                </Box>
                <Text>{card.claim}</Text>
                {card.blockedBy !== null && (
                  <Text dimColor>{`Not expressible: ${card.blockedBy}`}</Text>
                )}
                <Box flexDirection="row" columnGap={2}>
                  {PICKS.filter(({ pick }) => pick !== 'edit' || Input !== undefined).map(
                    ({ pick, label }) => (
                      <Button
                        key={`${card.id}:${pick}`}
                        plain
                        dimColor={current !== undefined && current !== pick}
                        label={`${current === pick ? '(•)' : '( )'} ${isAccepted && pick === 'accept' ? 'Accepted' : label}`}
                        onPress={() => choose($, card, pick)}
                      />
                    ),
                  )}
                </Box>
                {choice?.pick === 'edit' && Input !== undefined && (
                  <Input
                    key={`claim:${card.id}`}
                    label="New claim: "
                    value={choice.claim}
                    submitLabel={
                      isAccepted
                        ? 'keep (a changed claim makes it pending)'
                        : 'keep (stays pending)'
                    }
                    onInput={(value) => typeClaim($, card.id, value)}
                    onSubmit={(value) => typeClaim($, card.id, value)}
                  />
                )}
                {choice?.pick === 'reject' && (
                  <Text color="yellow">Applying deletes this card from the intent log.</Text>
                )}
              </Box>
            )
          })}
          {cardCount > 0 && (
            <Button
              key="apply"
              {...keyed('a')}
              plain
              dimColor={picked === 0}
              label={
                picked === 0
                  ? 'Apply (pick a decision first)'
                  : `Apply ${picked} decision${picked === 1 ? '' : 's'}`
              }
              onPress={() => applyChoices($, snap)}
            />
          )}
        </Box>
      )
    }

    const boundariesBody = (snap: Snapshot) => {
      if (snap.intentError !== null) return <Text color="red">{snap.intentError}</Text>
      if (boundaryCount === 0) return <Text>This project records no trusted boundaries.</Text>

      return (
        <Box flexDirection="column" rowGap={1}>
          {snap.trustedBoundaries.map((boundary) => (
            <Text key={boundary}>{`• ${boundary}`}</Text>
          ))}
        </Box>
      )
    }

    const body =
      snap === null ? (
        chosen === null && working === null ? (
          <Text>
            {`No specgen project found under ${root}. Run /specgen-pane with a project folder that holds .inductive.`}
          </Text>
        ) : (
          <Text dimColor>Loading…</Text>
        )
      ) : shown === 'intent' ? (
        intentBody(snap)
      ) : (
        boundariesBody(snap)
      )

    return (
      <Box flexDirection="column" rowGap={1}>
        {header}
        {projectLine}
        {status}
        {body}
      </Box>
    )
  })
}
