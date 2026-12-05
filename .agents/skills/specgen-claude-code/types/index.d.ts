export type Tab = 'intent' | 'boundaries'

// A pending intent card, in the shared workflow snapshot. `id` is the card's
// permanent UUIDv7 for specgen commands; `slug` is the name shown to people.
export type IntentQuestion = {
  id: string
  slug: string
  claim: string
  blockedBy: string | null
}

// Any intent card, whatever its decision.
export type CardRow = IntentQuestion & { decision: string }

export type Snapshot = {
  project: string
  intent: IntentQuestion[]
  intentError: string | null
  acceptedCount: number
  cards: CardRow[]
  trustedBoundaries: string[]
}

export type Decision = 'accept' | 'edit' | 'reject'

// What the person picked for a pending card; nothing is recorded until they apply.
// `claim` is the text in the edit field, which starts as the stored claim.
export type Choice = { pick: Decision; claim: string }

export type Notice = { kind: 'info' | 'warning' | 'error'; text: string }

declare module 'claude-code' {
  interface PluginState {
    'specgen-claude-code': {
      projects: string[]
      project: string | null
      snapshot: Snapshot | null
      tab: Tab
      choices: Record<string, Choice>
      busy: string | null
      notice: Notice | null
    }
  }
}
