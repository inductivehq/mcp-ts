# Lowering code to Lean

A compiler lowers root functions and everything they reach to `Iris.InductiveLang`, a language
defined in Lean 4. `tsleanc` lowers TypeScript, and `pyleanc` lowers Python. Each lowered function
gets a Hoare triple: its spec states what the triple requires and ensures, and its proof is an Iris
proof of that triple. The rest of the codebase is unrestricted.

This file covers what applies to both languages. Also read [python.md](python.md) or
[typescript.md](typescript.md) (or both when a project lowers both languages). To prove that an app
follows a Lean machine, read [machines.md](machines.md).

## Steps

1. Set up the project once ([Setup](#setup)).
2. Write the code. Keep effects (such as I/O, databases, clocks, and randomness) in callers and pass
   their results as arguments.
3. Run `specgen lower`. If it reports code the compiler cannot lower, follow
   [When a compiler rejects code](#when-a-compiler-rejects-code).
4. Write each function's claim in its `Spec/` file and its proof in its `Proof/` file
   ([Generated files](#generated-files)).
5. Run `lake build` in the Lean project. Fix any failure in the proof, or in the code when the claim
   is false.
6. Run `specgen report --no-publish` (requires elan on `PATH`; see [Setup](#setup)). It checks that
   generated files are current, builds the Lean packages (reusing the `lake build` output from step
   5), and audits the theorems backing intent cards. Add `--replay` to also replay them in a fresh
   kernel.
7. Commit the code, the generated Lean, the specs, and the proofs together.

In CI, run `specgen report --no-publish`. Use `lake build --wfail` to fail on every warning,
including `sorry`.

## Functional core and narrow boundaries

Design verifiable features with a **functional core, imperative shell** split so that accepted
claims apply directly to lowered code without avoidable Stage 1 expressibility blockers:

- **Pure domain logic in lowered modules.** Place business calculations, thresholds, date or age
  comparisons, state transitions, and view-state mappings in pure TypeScript or Python functions
  reachable from the unit's `roots`.
- **Narrow I/O and SQL/storage shells.** Keep database queries, D1/SQL statements, HTTP handlers,
  clocks, and randomness in thin callers or externals. Store and fetch raw fields or timestamps, and
  compute domain arithmetic or date math in lowered functions rather than inside SQL query strings
  (such as `julianday('now')`).
- **Explicit styling and boundary tokens.** Express UI visual states with explicit semantic state
  keys or tokens mapped through declared trusted boundaries instead of opaque CSS rules or implicit
  stylesheet selectors.

## Rules

- Specs state what the product promises in terms a reviewer can check against the requirements. Do
  not restate the implementation.
- Never weaken a spec or add a hypothesis just to make a proof pass. Instead, fix the code, or
  report that the claim does not hold and include the counterexample.
- Never edit generated files.
- Make each library's root file import every other file in the library. Do not set `globs` in a
  `lakefile.toml` ([Root files](#root-files)).
- Do not change the Lean toolchain version; it matches the InductiveLean library.
- Name each variable in the Lean you write after what it stands for, such as `balance`, `amount`,
  `request` or `events`. This covers the statements in `Specgen.lean`, specs, proofs, and modules
  such as Lean machines. Do not use a single letter such as `b`, `n` or `r`, an abbreviation such
  as `cfg` or `es`, or a letter with a subscript or prime such as `l₀` or `l'`. Name a hypothesis
  after what it states, such as `hReachable` rather than `h1`. Two kinds of names may stay short: a
  type parameter that can be any type, such as `α`, and a name that a compiler wrote into a stub,
  such as `s` in a spec stub. People check statements, specs and proofs by reading them.
- Name each definition, theorem and file in the Lean you write after what it does or states, in
  full words. Do not abbreviate, as in `absPy` for a map from Python values or `Abs.lean` for the
  file that holds it. Name a map from one type to another `toX`, as Lean's library does with
  `Int.toNat`. Name a theorem after what it states, such as `toMachine_inj` for a theorem that
  `toMachine` takes different values to different results.

## When a compiler rejects code

`specgen lower` stops when the roots reach code the compiler cannot lower. Each error reports the
source position and what the compiler rejected:

- `pyleanc` lists every problem with an error code. Each line ends with either a fix hint (for
  invalid code) or a note that `pyleanc` does not support that Python feature yet.
- `tsleanc` also lists every problem it finds, without error codes or hints, followed by the total
  problem count.

```text
/project/src/gate.py:9:41: VP013 float type. pyleanc does not support this yet.
/project/src/gate.ts:1:1: unsupported class declaration
```

- **Invalid code** (such as a syntax error, a type error, or a missing `return`): fix the code.
- **Valid code that the compiler cannot lower:** add support to the compiler. Do not rewrite the
  code to avoid the error, and do not remove the function from the roots.
- **You cannot change the compiler** (this project does not contain its source): report the error
  and leave that function unverified.

## Setup

Install Lean through elan, Lean's version manager:

```sh
curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
```

Generated code imports the InductiveLean library. Set `SPECGEN_INDUCTIVE_LEAN` to that directory.
Lake path dependencies can be outside the project.

Configure a Lake package and list what to lower in `verification-targets.toml` at the project root.
All paths in this file are relative to it. See your language's file for its `[[lean.emit]]` entry.
Set each entry's `out` to the package directory followed by the module path (for example,
`.inductive/lean/Gate` for module `Gate`).

```toml
[lean]
packages = [".inductive/lean"]
```

Selected packages and authored proof files must be inside the project. Specgen reports paths
relative to the project root.

Each entry covers one language. To lower both languages, give each its own entry and module.

If a selected package has no lakefile, `specgen lower` creates `lakefile.toml`, `lean-toolchain`,
and `.gitignore`, with one Lean library per module. It does not touch a package that already has a
lakefile, so if you later add a module with a new first name, add its `[[lean_lib]]` and
`defaultTargets` item to the lakefile yourself.

Set `umbrella = false` in each `[[lean.emit]]` entry. Then write each library's root file yourself
([Root files](#root-files)).

After the first generation, run `lake update` in the package. The package stores its dependencies in
InductiveLean's `.lake/packages`. If InductiveLean is already built, it reuses that build of
iris-lean. Otherwise, `lake update` downloads iris-lean from GitHub and the first `lake build`
builds it, which takes several minutes. Cache that directory in CI.

`specgen report` requires elan on `PATH`. Run `lake update` in each package first so Lake fetches
dependencies and installs the toolchain pinned in `lean-toolchain`. The checks build each package in
place with that toolchain (using and updating its existing `.lake` output, just like `lake build`),
and then audit each theorem.

A passing check rules out:

- a theorem that uses `sorry`, or any axiom other than `propext`, `Classical.choice`, and
  `Quot.sound`;
- a proof of a statement different from the frozen expected claim;
- a proposition that imports a hand-written module containing a theorem
  ([Immutable modules](#immutable-modules));
- with `--replay`, a proof that a fresh kernel rejects ([Replay](#replay-in-a-fresh-kernel));
- inputs that changed while the check ran.

A passing check does **not** rule out:

- **Tampered `.olean` files.** Lake rebuilds a module when its source or imported sources change,
  but otherwise trusts existing `.lake` output. A hand-edited `.olean` file could still pass.
- **Malicious build-time code.** `#eval`, macros, and `lakefile.lean` run programs during a Lean
  build. That code runs as you, with network access and access to your files, so a proof file could
  change its own check. The checks pass Lean only a short list of environment variables (keeping API
  keys and tokens out of that code), but this does not contain that code. Review proof files as you
  would any code that runs at build time.

## Generated files

Given a Lake project `P`, `module = "M"`, `out = "P/M"`, and a function `F` in a source file with
namespace `N` (defined in your language's file):

| Path                                               | Owner                                                                           |
| -------------------------------------------------- | ------------------------------------------------------------------------------- |
| `P/M/Types.lean`, `P/M/Code.lean`, `P/M/Link.lean` | The compiler; never edit them                                                   |
| `P/M.lean`                                         | You, with `umbrella = false` ([Root files](#root-files))                        |
| `P/M/TypeLemmas.lean`                              | The compiler: lemmas about `Types.lean`, such as `T.wp_alloc`; proofs import it |
| `P/M/Triple/N/Triples/Defs.lean` (TypeScript)      | tsleanc: `F.Pre`, `F.Post` and `F.triple`                                       |
| `P/M/Triple/N/Triples.lean`                        | TypeScript lemmas and instances, when present, or Python triples                |
| `P/M/Spec/N/F.lean`                                | You: the claim. Generation writes a stub when the file is missing               |
| `P/M/Proof/N/F.lean`                               | You: the proof. Generation writes a `sorry` stub when the file is missing       |

Running `lake build` in `P` builds the modules that `P/M.lean` imports, directly or through other
modules. `Link.lean` applies each proof to its callees' proofs, so a theorem depends on every proof
below it. Each dotted segment of `N` maps to one directory.

## Root files

The root file of the library `M` is `P/M.lean`. Lake builds the root file and the modules that it
imports, directly or through other modules. It ignores any other file in the library. A proof that
the root file does not reach can therefore break without failing `lake build`.

- Make the root file import every other file in the library, directly or through other files. When
  you add a file that no other file in the library imports, such as the proof of a card, import it
  in the root file.
- List every library in `defaultTargets`. Do not set `globs` in a `lakefile.toml`.
- Do not import the root file in another file of its library.

Without `umbrella = false`, the compiler rewrites the root file on each run. That file imports only
`Types`, `TypeLemmas` (TypeScript only), `Code`, and `Link`. They do not reach files such as
`Specgen.lean` or your own theorems. Set `umbrella = false` in the `[[lean.emit]]` entry and write
the root file yourself, for example:

```lean
import Accounts.Types
import Accounts.TypeLemmas
import Accounts.Code
import Accounts.Link
import Accounts.Axioms
import Accounts.Guarantees
import Accounts.Specgen
```

A `specgen formalize` session may not change the root file. Import a new `Specgen.lean` in the
`specgen prove` session that follows it.

## Spec files

The generated Triple file defines `F.Pre` (one field per parameter) and `F.Post` (with `old : F.Pre` and
`ret`). A generated spec stub sets its conditions to `True`. Replace them.

- State the claim in product terms in the doc comment. Reviewers read the spec, not the proof.
- Keep the conditions as `@[simp] abbrev` so `simp` unfolds them.
- Aim for a spec that holds for every input. Add a `requires` only for a real precondition, and
  explain why in the doc comment.
- A triple describes one call. To state a claim about two calls (such as "a higher plan allows
  everything a lower plan allows"), define a model function in the spec file that specifies each
  result exactly, then prove the claim as a lemma about that model: `def allows.model …`,
  `s.ret = allows.model …`, and
  `theorem allows.model_monotone … := by cases low <;> cases high <;> simp_all [allows.model, …]`.
- A spec file may import other spec files (such as a callee's) to use their models.

When you add a parameter, `Pre` gets a new field and existing conditions still build. When you
remove or rename a parameter used by a condition, Lean reports the line in the spec file. Fix the
condition there, or delete the file so generation writes a new stub.

- **Frame unrelated record fields.** When a function or contract reads or updates a record, state
  conditions per field (`s.ret.title = …`) or with record-update syntax
  (`{ s.old.item with status := … }`) instead of asserting whole-record equality or positional
  `⟨…⟩` constructors over uninspected fields. Keep authored contracts, codecs, and storage stand-ins
  framed over arbitrary unrelated fields—using per-field predicates, partial field ownership, or
  frame hypotheses that quantify over untouched fields—rather than closed fixed-field lists or
  full-row encodings. Adding an optional or computed field then leaves unrelated specs valid.

## Proof files

The proof stub takes the spec of each function `G` that `F` calls as a hypothesis `wp_G`. Proofs
follow one pattern: introduce the arguments, step through the code with `wp_pures`, and close the
postcondition. Both languages use the same tactics.

- **Pure goals.** Keep a pure `requires` with `iintro %Φ %h HΦ`, and unfold it with `simp at h`.
  After `ipureintro`, use `simp` to reduce the conditions, then finish with `omega`, `rfl`, or
  lemmas.
- **Branches.** `wp_pures` stops at an `if` with an unknown condition. Split, simplify, and
  continue: `by_cases h : a < b`, then `simp only [h, decide_true]` (or `decide_false`, plus
  `Bool.not_true`/`Bool.not_false` for `not`, `>`, and `>=`), then `wp_pures`.
- **Locals.** A reassigned local is a cell: allocate with `wp_alloc r with Hr`, then use `wp_load`
  and `wp_store`.
- **Compositional verification over hardcoded replay counts.** Prove behavior over arbitrary
  executions using compositional function/handler specs (`F.wp`) and `Machine` / `System`
  invariants with abstract or inductive transition bounds rather than hardcoding execution step
  counts, chunk sizes, or slice counts (`slices`, `steps`) in authored Lean replay plans (such as
  `*.Replay.Plan` modules). Any unrelated code or schema edit shifts compiled step counts and
  breaks fixed slice/chunk plans. If trace partitioning is needed for a concrete driver check,
  compute it dynamically in tooling rather than hardcoding chunk or slice counts in authored Lean.
- **Lints.** `lake build --wfail` fails on every warning, including style lints such as a `<;>` with
  one goal, a tactic that never runs, or an unused `simp` argument. Split cases explicitly instead.

Any theorem backing an intent card must depend only on `propext`, `Classical.choice`, and
`Quot.sound`. Lean adds the axiom `sorryAx` to every theorem that depends on `sorry`, directly or
through other theorems.

Check `F.wp` from `Link.lean`, not `F.wp_proof`. Because `F.wp_proof` takes its callees' specs as
hypotheses, its axioms do not cover the proofs below it. Since `Link.lean` is generated, put the
check in your own file inside the Lean library (such as `P/M/Axioms.lean`). Import that file in the
[root file](#root-files). It fails to build when the axioms change:

```lean
import M.Link

/-- info: 'M.N.F.wp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms M.N.F.wp
```

`whitespace := lax` ignores the line breaks that Lean adds to the message when a theorem's name is
long.

## Backing intent cards

In each selected Lake package, `<Namespace>/Specgen.lean` binds theorems to accepted cards using
complete Lean propositions:

- Every accepted card needs either a backing theorem or an explicit coverage gap here. A pending,
  missing, or blocked card invalidates the backing.
- Edit this file only in a `specgen formalize` session, as its brief says. Run `specgen formalize`
  again after a claim changes. That session may also add new theorem-free modules, such as `Spec/`
  definition modules, for the statements to import. `specgen formalize --validate` checks them, and
  the statements and their imports are immutable from then on.
- State each card's claim in its own terms, so a reviewer can check it against the card. Describe
  the actual inputs, results, state changes, or effects of the lowered program. In the example
  below, a deposit adds its amount to the balance. Equality with a copy of the implementation can
  hold with the same bug in both versions.
- For TypeScript, follow the [proof authoring rules](typescript.md#proof-authoring) for backing,
  function specs, and supporting proofs.
- Check each proposition against a plausible bug in a covered execution. A change to the code
  that breaks the claim must make the proposition false.
- Each proof file's `path` is relative to the project root.
- The file holds only imports, the bindings comment, and one definition per statement, with a blank
  line between definitions:

```lean
import Lean
import Accounts.Link

/-! Specgen intent backing

[[backing]]
cardIds = ["0193a8f2-7c1a-7b3d-8f10-4b2e9a1c3d5e"] # deposit-balance
theorem = "Accounts.«a deposit adds its amount to the balance»"
module = "Accounts.Proof.deposit"
explanation = "Deposits increase the account balance by the amount."
proposition = "Accounts.Specgen.«a deposit adds its amount to the balance»"
files = [{ path = ".inductive/lean/Accounts/Proof/deposit.lean", purpose = "Prove deposit." }]

[[blockers]]
cardId = "0193a8f2-7c1b-7e01-9a44-0c6d2f8b7e19" # refund-window
reason = "The compiler cannot express the clock this claim depends on."
-/

def Accounts.Specgen.«a deposit adds its amount to the balance» : Prop := (
  ∀ balance amount : Nat, Accounts.deposit balance amount = balance + amount
)
```

`cardIds` and `cardId` hold the cards' UUIDv7 `id`s from `.inductive/agent/requirements.json`.
Write each card's `slug` in a `# <slug>` comment beside it, so a reader can follow the bindings
without comparing hex digits. In TOML strings, escape a slash next to a dash as `\u002f`, because
`-/` ends the comment.

Name each proposition `<Namespace>.Specgen.<name>`, where `<name>` states the claim as a short
phrase between `«` and `»`. Lean allows spaces there.

- Use plain words, as a card does, and leave the details for `explanation`.
- Keep the name on one line, without double quotes, backslashes or `-/`.
- Keep the theorem's full name within 256 bytes.
- Give the theorem named in `theorem` the same `<name>` in another namespace, as above. The theorem
  must have that exact proposition as its type.

Specgen reports a problem when a proposition and its theorem end in different names. The compiler
names each function's theorem `F.wp`. When a function's spec states the card's claim, back the card
with a theorem of your own that applies `F.wp`, named after the claim. Put it in a file that imports `M.Link`, such as
`P/M/Guarantees.lean`.

Comments in Lean source select supporting theorems and supply the report's scope:

```lean
-- Supporting proof: Accounts.accounts.deposit.wp | Deposits increase the account balance.
-- Assumption: The source compiler and authored specifications describe the application.
-- Outside proof: External services and browser delivery.
```

The audit loads the theorem from the module containing its comment, so that module must import the
theorem.

### Immutable modules

A proposition in `Specgen.lean` may import only immutable modules from the project's own Lean
packages (those listed in `[lean] packages`). Libraries outside those packages, such as
InductiveLean and Veact, are not checked.

A module is immutable when it is generated, or when it is hand-written and declares no theorems. The
audit checks module content, never file names. Importing `Accounts/Proof/deposit.lean` or a helper
file like `Accounts/Model.lean` that contains a theorem fails the same way, and the error names the
module and its first theorems.

- **What counts as a theorem:** any `theorem` or `lemma` in source (private or not), or one that a
  command such as `@[ext]` adds on request.
- **What does not count:** Lean's own facts—structure projections, injectivity and `sizeOf` lemmas,
  equation lemmas, and proofs Lean abstracts out of a definition (a `decreasing_by` proof or a proof
  inside a body). Instances do not count either, even for a class in `Prop`, because a definition
  may need one to compile.
- **Helper lemmas used by definitions:** a separate lemma used by a definition or instance counts as
  a theorem. Inline its proof into the definition, or move the definition to a module without
  theorems.
- **Generated files:** generated files are immutable. Specgen knows which files its generation step
  writes, and its generated-files check keeps them equal to their sources. Files that generation
  writes once, such as `Spec/` and `Proof/` stubs, are hand-written.

To state a claim, put the definitions it needs in a module without theorems, import that module in
the proposition, and keep the theorems and proofs in modules that import it. A writable file for a
backing cannot be `Specgen.lean` or any module reached by the proposition's imports.

### Replay in a fresh kernel

With `--replay`, the report also runs `lake comparator` for each theorem backing a card. Specgen
writes a challenge module and a solution module into the Lake package and removes them afterward.
The challenge states the theorem's proposition from `Specgen.lean` with a `sorry` proof; the
solution proves it with the backed theorem. A fresh process checks that proof in Lean's kernel and rejects `sorry`, any axiom
beyond the three above, or a proof of a different statement (such as one with an added hypothesis).

On Linux, `lake comparator` runs in its `bwrap` sandbox when `bwrap` is on `PATH`. Without `bwrap`
(as on macOS), Specgen runs it with `--inadvisably-no-sandbox` and notes this in the check output;
the project's lakefile, tactics, and macros then run with your permissions.

Replay adds the time of one export and kernel check for each theorem and its dependencies. A report
at audit level can publish the guarantee report. In Vera, select **Replay proofs** to request the
additional kernel check.

## What a proof covers

- Proofs cover the generated InductiveLang program. Both the compiler's lowering from source and
  InductiveLang as a model of the source language are trusted. If either is wrong, a proof is about
  a different program.
- A proved triple shows that the code does not get stuck (for example, on a division by zero) and
  states what holds if the call returns. It does not prove that the call returns.
- Code outside the roots' reach and the callers that build inputs are not covered.
- `sorry` proves nothing. `lake build --wfail` fails on it.
