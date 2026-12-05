# Proving that code follows an authored Lean machine

Use a `Machine` from `InductiveLean.StateMachine` for a single transition system. For a client
and server with independent steps, use `System` from `InductiveLean.StateMachine.System`.

1. Define the machine's state, events, initial states, and transitions in authored Lean. Give the
   model its own types. Write each transition from the rule that the cards state, not from the
   code's handlers. A machine copied from the handlers has their bugs. Prove invariants over
   reachable states with `IsInductive`. Use executable Lean scenarios to check representative runs.
2. Select the Lake package and configure the source roots with `[[lean.emit]]` in
   `verification-targets.toml`. Run `specgen lower`. When the frontend and backend use different
   languages, lower them into separate modules and import both into the refinement proof.
3. Project the lowered values into machine states. Prove that the compiled entry points implement
   the machine transitions and that the initial code state projects to an initial machine state.
   Model each outcome the runtime permits, including failed or lost replies when they matter.
   State the assumptions on transport, scheduling, the browser, and other external behavior.
4. Connect the refinement theorem to the exact accepted claims in the package's `Specgen.lean`.
   Follow [Backing intent cards](common.md#backing-intent-cards) for unsupported claims, assumptions,
   and supporting proofs. Run `specgen report --replay --no-publish` and inspect the theorem and
   replay results before publishing a report.

For a mounted app that selects among account revisions, see
[Proving what a page shows after versioned replies](versioned-replies.md).

## Refinement theorem or separate theorem

Back a card with the refinement theorem only when its claim can fail in a real run even though
every function meets its own spec. Examples are claims about the order of requests, about several
clients, about every state of a run, or about steps that a user takes over time, such as a reload or
a retry. Back a card with its own theorem when one call's result decides it. For example, a filter
returns exactly the matching items, or an update keeps a field that it doesn't change.

Two signs show that a claim is in the wrong place:

- A separate theorem assumes something about the rest of the app, such as "the stored IDs are
  distinct" or "this reply answers this request". If only the whole run makes that assumption true,
  back the card with the refinement theorem, or prove the assumption there.
- A part of the refinement theorem's conclusion follows from one step. A separate theorem states
  it with less work, and it doesn't change when the machine changes.

Base both kinds of theorem on the same contracts for the platform and the database. The report then
lists one set of assumptions. The refinement proof can use the separate theorems as lemmas.
