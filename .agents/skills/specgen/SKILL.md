---
name: specgen
description: Use this skill in projects when planning, implementing, debugging, reviewing, refactoring, or removing product behavior. Common triggers include feature requests, bug fixes, behavior changes, design reviews, and questions about product guarantees, even when specgen is not named. Use it to clarify requirements and edge cases, implement accepted intent and designs with linked specifications, verify code and check affected guarantees, and report established evidence, assumptions, gaps, and freshness.
---

# specgen

## Essential rules

- Carry one behavior proposal through propose, review, implementation, and report;
  intent and design questions belong to the same conversation. Specgen report --status
  and lower support these stages.
- Resolve material product choices before dependent work. Explicit human decisions authorize
  behavior; silence, defaults, dismissal, code behavior, and passing checks do not.
- Review the current claims, scenarios, and assumptions with the human. Record intent
  decisions through review; do not hand edit acceptance.
- Implement accepted claims using the current design, keeping domain logic in a verifiable
  functional core with narrow I/O, storage, and styling boundaries.
  Keep unresolved questions and dependent work visible; reuse unchanged accepted decisions.
- Preserve the full claim and expose expressibility blockers. Never weaken intent for a proof.
- Claim verification only from a freshly verifying guarantee report. Distinguish executable
  scenarios and code proof.

## Four stages

Specgen owns behavior artifacts and evidence. The assistant owns the conversation and
implementation. Run any command with `--help` to see its flags.

### 1. Propose behavior

1. If the project layout is missing, initialize it first with
   `specgen init --project <dir> --agent all`.
2. Run `specgen propose --project <dir> --embedded-in-assistant` with your source selections and
   feature request. Ordinary proposals capture existing context.
3. Reuse accepted claims, then submit one proposal with
   `specgen propose --file <proposal.json>`. Include pending claims, assumptions, blockers, and questions.

Cards stay in `.inductive/agent/requirements.json`. Keep scenarios, questions and request context in the host conversation.

**Asking product questions:**

- Ask one concrete product question at a time using the host's question tools.
- Word questions and claims from the view of someone using the app, and name the app as that
  person would. Use the name that the project's AGENTS.md gives. Otherwise derive one from the
  project's own description (README title, page title, package name, then directory name) without
  framework or example words, such as "the todo app". If none is clear, say "the app". The host
  that runs the conversation is not the app; never make the host the subject of app behavior.
- Cover preserved state, changed outcomes, retry/cancellation behavior, and external effects where
  relevant.
- A model counterexample may raise another question in the same conversation.
- Omit question IDs, revision tokens, compiler details, and checker configuration from human-facing
  questions.

**Writing claims and handling open questions:**

- Write each claim as a natural sentence describing behavior and value, without proof terminology.
- Give each new card a short kebab-case slug and no id; Specgen mints its UUIDv7 id. Edit an
  existing card by its id.
- Do not infer intent from existing code or weaken an accepted claim.
- Keep each unresolved question alongside its affected claims and dependent implementation
  work.
- Continue independent work while answers are pending.

### 2. Review the combined behavior

1. Run `specgen review` to present the current claims, assumptions, and gaps.
2. Incorporate the human's feedback into the current files.
3. Record explicit intent decisions with `specgen review` (add `--dry-run` to preview). Name cards
   by id or slug with `--accept`, `--reject`, or `--defer`. Use `--edit '<id>=<new claim>'` for an
   explicit human edit, with `--claim '<id>=<previous claim>'` to check the reviewed text. Use
   `specgen propose` for assistant drafts.

**Review rules:**

- Editing an intent claim returns it to pending. Reuse accepted decisions and resolve new product
  choices with the human.
- Inspection does not run evidence tools.
- `.inductive/agent/decision-history.jsonl` holds published human decisions, including rejections of
  removed cards. Git tracks both intent files with the rest of the project.
- Vera hosts the review. Slack only coordinates messages for Vera: it relays Vera's questions,
  decisions, and progress. A decision made through Slack is a Vera decision; other Slack messages
  record no decision. Respect deferrals, denials, participant authorization, and Vera's explicit
  Start.
- Vera's Start handoff can carry `previewFeedback`, the human's notes on the preview, oldest first,
  and `previewPage`, a copy of the last preview page. Follow the feedback as design guidance for
  how the changed interface looks. It is not an accepted claim and is never verified. Vera already
  turned feedback that changes behavior into accepted claims; if an item still disagrees with an
  accepted claim, follow the claim and ask the human. Read `previewPage` only as a reference for
  that feedback.

### 3. Implement and prove the accepted cards

After review, run `specgen lower --project <dir> --sources <paths...>` to read accepted claims
and project paths, and to generate configured artifacts. Pass `--no-generate` for context
without writes. Specgen returns accepted intent and project paths without bundling
source contents.

**Scope and setup:**

- Implement only accepted cards. A pending or deferred card blocks only its own work, even though
  `report --status` reports `needs-review`. Return new product choices to propose and review.
- Select Lake packages under `[lean]` in `verification-targets.toml`. Lake and `Library.toml`
  metadata supply libraries and compiler settings; add `[[lean.emit]]` entries for standalone
  emission.
- Keep the behavior of every accepted claim in code that the verification targets lower. Add each
  new module for that behavior to the roots of its `[[lean.emit]]` entry, or import it from an
  existing root. Fix code that the compiler rejects instead of leaving it out of the roots.
- Follow a **functional core, imperative shell** split so accepted claims stay expressible:
  - Place pure domain calculations, thresholds, state transitions, and mappings in pure TypeScript
    or Python functions inside the lowered verification target modules.
  - Keep I/O, database, and D1/SQL queries narrow: store and fetch raw rows, fields, and
    timestamps instead of embedding domain arithmetic or date math (such as `julianday('now')`)
    inside SQL query strings.
  - Map UI styling and visual states through explicit semantic state keys or tokens backed by
    declared trusted boundaries rather than opaque CSS rules.
- For TypeScript, state properties of the lowered program and prove them against its generated
  code. Never write or extend a Lean copy of TypeScript implementation logic, including partial
  copies or copies in supporting proofs. Keep existing copies out of new or revised specs and
  proofs. Report the precise gap when the tooling cannot verify the claim.
- When a claim depends on stored data, describe the data and its storage effects in the Lean model.
  Prove that the lowered code performs the required reads and writes.
- TypeScript checks use `tsleanc`. Python checks use the `pyleanc` named by `SPECGEN_PYLEANC`.
- Before lowering code to Lean or writing specs and proofs, read `lean/common.md` and the guide for
  your language (`lean/python.md` or `lean/typescript.md`). These files sit next to this skill in
  `.agents/skills/specgen/` in the project.

**Editing files and generated output:**

- Run `specgen lower` to generate the configured artifacts.
- Inspect source signatures, `Spec/`, `Proof/`, and authored Lean model files with the assistant's
  repository tools. Edit implementation, `Spec/`, `Proof/`, and authored helper modules directly.
- Never edit compiler-generated files: the compilers rewrite `Triple/`, `Types.lean`, `Code.lean`,
  and `Link.lean`. Their spec and proof stubs are written only when missing.
- `TypeLemmas.lean` is also generated and holds lemmas about `Types.lean`; import it in proofs that
  need them.
- Make each Lean library's root file import every other file in the library. Lake ignores a file
  that the root file does not reach. Do not set `globs` in a `lakefile.toml`. See `lean/common.md`
  ("Root files").

**Binding theorems and documenting scope:**

- `<Namespace>/Specgen.lean` binds theorems to accepted cards using complete Lean propositions. A
  binding asserts that the theorem covers the complete claim; never back a broader guarantee with a
  partial result.
- Only `specgen formalize` writes `<Namespace>/Specgen.lean` (see below); never edit it yourself.
  Rerun `specgen formalize` after any claim edit, and review every backing theorem and spec. See
  `lean/common.md` for the file format.
- Mark supporting theorems with `-- Supporting proof: <theorem> | <explanation>` comments in Lean
  source. State scope with `-- Assumption:` and `-- Outside proof:` comments.
- Keep unchanged proof coverage and leave unsupported claims visibly unverified.

**Auditing proofs:**

- Run `specgen report --no-publish` to check generated file freshness, build Lean, and audit
  configured theorems. Add `--required-proofs <paths...>` to check coverage in the same run, and
  inspect report gaps for missing intent backing.
- A successful generation or build is not enough for verification:
  - Each audited theorem must prove a proposition and depend only on `propext`, `Classical.choice`,
    and `Quot.sound`. Any `sorry` in its dependencies blocks verification.
  - The audit rejects any proposition whose imports reach a hand-written module that declares a
    theorem (checked by content, not by file name). Keep definitions needed by a statement in
    modules without theorems. See `lean/common.md` ("Immutable modules").
  - A report verifies at audit level: the Lake build and these audits. `specgen report --replay`
    also replays each backing theorem in a fresh kernel with `lake comparator`. See
    `lean/common.md` ("Replay in a fresh kernel").

#### Formalize and prove

`specgen formalize` derives the backing for each accepted card—either a Lean proposition or a
blocker explaining why none exists—along with the files that will prove it. `specgen prove` writes
and checks those proofs. Both run in a session that starts with a brief:

1. **Formalize:** Run `specgen formalize` to get a session ID and brief. Edit each selected
   package's `<Namespace>/Specgen.lean` as directed by the brief. Check your work as often as needed
   with `specgen formalize --session <id> --check`.
   - When a statement needs definitions that no module has, add a new module without theorems to a
     selected package, such as a `Spec/` definition module, and import it. Formalize may not change
     other existing files.
   - Run `specgen formalize --session <id> --validate` to check it and, when it passes, make the
     statements and the modules that they import immutable.
2. **Prove:** Run `specgen prove --session <id>` to continue with a proof brief, or run
   `specgen prove` without `--session` to start a session for the current backing. Edit the proof
   files in place as directed by the brief.
   - Check progress with `specgen prove --session <id> --check`, or `--check --file <path>...` to
     build only selected modules.
   - Submit and check an attempt with `specgen prove --session <id> --validate`.
   - Print a brief with the diagnostics of a failed validation with `--repair`.
   - Changing any file outside the brief's scope causes the session to refuse to continue.

**Formalize and prove rules:**

- Intent cards capture human feedback only. Never ask the human to approve formal verification or
  store Lean tooling metadata on cards.
- Derive complete propositions and explicit coverage blockers before writing proofs.
- Reuse `verification-targets.toml`, Lake, and `Library.toml` metadata.
- Keep statements unchanged during proof repair.
- Validation is not final verification; run `specgen report`.
- Passing supporting theorems does not establish a broader intent claim.
- State each claim in its own terms. A proposition that only equates the code's result with a Lean
  copy of the code does not check the claim
  ([Backing intent cards](lean/common.md#backing-intent-cards)).

#### Authored Lean machines

When a claim depends on transitions or interleavings, see [authored Lean machines](lean/machines.md)
for the relation between the compiled implementation and the machine. The guide also says which
cards need the machine's theorem and which need their own theorem.

### 4. Report the product and evidence

Run specgen report --json to check current generated files, build Lean, audit theorem
dependencies, and refresh .inductive/agent/reports/guarantees.md. This uses the [lean] selection in
verification-targets.toml and needs elan on PATH. A nonverifying report never promotes a claim.

Inspect the running product and relay the report's actual guarantee buckets, assumptions,
pending/blocked claims, coverage, and freshness. Without fresh proof say implemented but not verified.
Executable scenarios cover individual runs; refinement covers supported
mapped calls; none may silently supply another's evidence. Failed generation leaves the old report
stale. Return requested behavior changes and materially changed designs to propose and review.
Removing a claim rejects its guarantee and does not authorize removal of runtime behavior.
