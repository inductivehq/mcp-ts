# Python

Read [common.md](common.md) first.

## Functional core and narrow boundaries

Keep behavior covered by intent cards inside pure Python functions that `pyleanc` lowers directly,
and keep platform boundaries thin:

- **Domain core.** Put calculations, thresholds, timestamp comparisons, state transitions, and
  display-state mappings in pure functions reachable from `roots`, using `int`, `bool`, `str`,
  `Enum`, frozen dataclasses, Pydantic models, or `tuple`s rather than floats or unmodeled
  containers.
- **SQL and runtime I/O.** Keep FastAPI/HTTP handlers, database queries, clocks, and `dict`/`Any`
  adapters in thin boundary callers or `external` / `Protocol` helpers. Store and fetch raw fields
  and integer timestamps in SQL instead of embedding domain arithmetic or date math in SQL query
  strings, and pass parsed values and timestamps into lowered functions.
- **UI styling boundaries.** Return explicit semantic state keys or enum/literal tokens from
  lowered Python functions and map them through declared trusted boundaries rather than opaque
  template or CSS rules.

## Configuration

Specgen runs the pyleanc specified by `SPECGEN_PYLEANC`.

```toml
[[lean.emit]]
sourceRoot = "src"
roots = ["src/gate.py"]
external = ["src/pricing.py:fee"]
out = ".inductive/lean/Gate"
module = "Gate"
umbrella = false
```

A root is `path.py` or `path.py:function`. Python module names are relative to `sourceRoot`, which
defaults to the first root's directory. A function's namespace `N` is its Python module.

Each `external` entry names a function the same way a root does, `path.py:function`, with a path
relative to the targets file. `sourceRoot` only sets the Python module names. See
[Externals](#externals).

With `umbrella = false`, you write the library's root file yourself. See
[Root files](common.md#root-files).

An external that may raise is also named in `throws`, in the same form, as in
`throws = ["src/store.py:read_count"]`. A method of a `Protocol` class is named
`path.py:Protocol.method`. See [Exceptions](#exceptions).

## Imports

A module may use every form of `import`: `import m`, `import m as n`, `from m import a, b` and
`from m import (...)`, for modules under the source root and for modules outside it. pyleanc reads
an import only when a root reaches a name that comes from it, and then checks only that name and what
it uses. A module that a root imports from may hold FastAPI routes, Pydantic models or any other
Python that no root reaches.

Code names a module under the source root in full: `m.f(...)`, `m.T(...)`, `m.E.MEMBER`, and `m.T`
in a type, also as `m.T | None`. Here `m` comes from `import m`, `import pkg.m`, `import pkg.m as m`
or `from pkg import m`. Each lowers to the same Lean as `from m import f`. A package's code often
imports its own modules by the package's name, as in `from mage_backend import gem_ledger`, where
`mage_backend` is the `sourceRoot` directory. pyleanc reads that name as the source root, so the
module stays `gem_ledger`.

## Models and values

Specs use models (plain Lean values), while the code works on their InductiveLang values.

| Python | Model | InductiveLang value |
| --- | --- | --- |
| `int`, `bool` | `Int`, `Bool` | `intVal number`, `boolVal flag` |
| `str` | `List UInt32`, its code points; `str "pro"` is the literal | `strVal text` |
| `T \| None` | `Option T` | `None`, or the present value itself |
| `tuple[T, ...]` | `List T` | `tupleVal T.val models` |
| `tuple[A, B, C]` | `A × B × C`; `(a, b, c)` is its literal | `pairVal A.val (pairVal B.val C.val) tuple` |
| `Enum` | an `inductive`, as `Plan.FREE` | `Plan.val plan`: the member's index |
| frozen dataclass | a `structure`, as `{ cents := 5 : Money }` | `Money.val money`: its fields as pairs |
| Pydantic model | a `structure`, as for a frozen dataclass | `Booking.val booking`: its fields as pairs |
| class with an `__init__` | a `structure`, as for a frozen dataclass | `Teller.val teller`: its fields as pairs |
| `type U = A \| B` | an `inductive` wrapping each member, as `Decision.Allow ⟨3⟩` | `Decision.val decision`: injections |
| module constant `C` | `C.model` | `C` |

Names stay unchanged, except Lean keywords are escaped (for example, `«end»`). `//` and `%` map to
`Int.fdiv` and `Int.fmod`, which round toward negative infinity like Python. A zero divisor makes
the program stuck, so proofs must show the divisor is not zero.

## Python spec files

```lean
-- P/M/Spec/gate/admit.lean
@[simp] abbrev admit.requires (_ : admit.Pre) : Prop := True

/-- Free requests are capped at 4 seconds. -/
@[simp] abbrev admit.ensures (s : admit.Post) : Prop :=
  s.old.plan = .FREE → s.ret = true → s.old.seconds ≤ 4
```

Python strings encode as `.str32`. Both `utf32("pro")` and `utf32[0xD800]` retain code points,
including lone surrogates. Python `//` emits the floor division operator, and `%` emits
`fmod(a, b)`. Both operations remain stuck on a zero divisor.

## Python proof files

`Code.lean` shows each function's lowered code, which `wp_pures` steps through.

```lean
theorem is_even.wp_proof : is_even.spec (GF := GF) := by
  intro number
  iintro %post - Hpost      -- `%hRequires` instead of `-` to keep a pure `requires`
  wp_rec
  wp_pures
  imodintro
  iapply Hpost
  ipureintro
  simp
```

## Values outside the subset

A type that pyleanc does not model has the model `Val`, the value itself. These are `Any`, `object`,
`dict[K, V]`, `Mapping[K, V]`, `set` and the other containers, and a class from outside the source
root, such as FastAPI's `Request`. All of them are one type, so a `dict[str, str]` fits where a
`Mapping[str, str]` is expected. Their imports may use any form.

Code may bind such a value to a name or a parameter, keep it in a dataclass field, return it, put it
in a tuple, and loop over a `list[T]` of them. It may pass one to an external, to a library
function, or to a lowered function whose parameter has such a type. That is all it may do with one.
To read inside a value, put the code in a function that the unit names in `external`, and write the
spec of what that function returns.

A triple states such a value as `Val`: the argument `&invoice` is the value itself, and a `list`
of them is `tupleVal (fun value => value) invoices`. The compiled code holds a list as a literal,
and `tupleVal` computes only at default transparency, so `iapply Hpost $$ %([first, second])` may
fail to unify for a result that is a list. Rewrite the goal with
`have hPostOfEq : ∀ value other : Val, value = other → (post value ⊢ post other)`, then
`iapply (hPostOfEq (tupleVal (fun value => value) [first, second]) _ ?hEqual)` and prove
`?hEqual` by `rfl`.

`json.dumps(obj)` calls the shared external `InductiveLean.Python.Standard.json.dumps`, whose spec is
`ret = json.dumps.text obj`. `text` is a field of the shared class `json.dumps.Impls` that holds the
implementation, so the text is a function of the argument: the spec says nothing about which
function. A proof takes `h_dumps` and applies it to the value: `wp_apply (h_dumps obj)`. The result
is `json.dumps.text obj`, and an assumed spec of a storage external can say that it stores that text. The
shared stand-in, `Standard.json.dumps.standInImpls`, has the empty text for every value.

## Pydantic models

A class whose only base is `pydantic.BaseModel` lowers as a record of its annotated fields, as a
frozen dataclass does, and code may read its fields. The defaults, `Field(...)` arguments and
`@model_validator` and `@field_validator` methods are not lowered, because Pydantic runs them inside
validation.

A model is not frozen, but its Lean value holds its fields as validation left them. Lowered code
cannot assign a field, and the proofs assume that no external does either.

Code gets a model from `M.model_validate(x)`, where `x` has a type outside the subset, or from
`M.model_validate_json(text)`, where `text` is a `str`. Each is an external without being named, one
for each model class, so it has the files `Triple/<n>/Triples.lean` and
`Spec/<n>/M/model_validate.lean` for a model `M` in module `n`, and a hypothesis such as
`h_model_validate`. Write in its spec what the validators guarantee about the result. For
`seats: int = Field(default=1, ge=1)`, that is `1 ≤ s.ret.seats` in `ensures`. A proof then applies
the hypothesis and reads the result's fields from its `ensures`:

```lean
  wp_apply (h_model_validate payload) $$ [] with %booking %hBooking
  · ipureintro
    trivial
  wp_pures
```

A call that raises `ValidationError` returns nothing, so the spec says nothing about it. Code builds
a model only through validation, because a call such as `Booking(guest=a)` would skip the validators.
A stand-in for the external returns a record that the validators would accept, written as the
model's value: `(utf32("guest_1"), (#(.int 1), (#(.int 0), #())))`. Prove that it meets the spec with
`iapply Hpost $$ %(⟨[…], 1, 0⟩ : models.Booking)` and the spec's conditions.

## Classes

A class with an `__init__`, no decorator and no base but `object` lowers as a record of its fields, as
a frozen dataclass does, when its `__init__` only assigns fields (`self.f = <expression>`) and no
other method assigns one. A field has the type of the parameter that `__init__` assigns it from, or
its annotation, or the type of the value. A call of something outside the source root has a
type outside the subset.

A method `m` of a class `C` in module `n` is the function `n.C.m`, with `self` first, so a triple has
`self : C` as its first argument, and the files are `Triple/n/Triples.lean`, `Spec/n/C/m.lean` and
`Proof/n/C/m.lean`. Code reads a field as `self.f`, and calls a method as `self.m(...)` or `x.m(...)`
where `x` has type `C`. A proof applies a method's spec to the record: `wp_apply (wp_deposit self
account amount) $$ [] with %first %hFirst`. `C(...)` calls `n.C.new'`, which takes the
parameters of `__init__` and returns the record, so its spec says what the record holds:
`s.ret = ⟨s.old.ledger, s.old.limit⟩`. A method may be a root or named in `external`, as
`path.py:C.m`, and its external is `n.C.m`.

A class is not frozen, but its Lean value holds the fields as `__init__` set them. Lowered methods
never assign a field, and the proofs assume that no external does either.

A field that `__init__` assigns `asyncio.Lock()` has the type `asyncio.Lock`, not a type outside the
subset. See [Tasks and locks](#tasks-and-locks).

## Tuples with a type for each element

`tuple[A, B, C]` has a type for each of its two or more elements, unlike `tuple[T, ...]`, where all
the elements share one type. It may be a parameter, a field, a result, and the result of an
external, and its element types may be outside the subset, as in
`tuple[dict[str, Any], list[dict[str, Any]], dict[str, str]]`. Its model is the product
`A × B × C`, and its value is the pair of the first element's value and the value of the rest, so
`(a, b, c)` is the value `(a, (b, c))` and a proof finds `fst` and `snd` of it computed.

A display `(a, b, c)` builds one when its expected type is a fixed tuple or its elements have
different types. `a, b, c = value` gives each name the element at its position, for a `value` of a
fixed tuple type with one element for each name. A name that already exists is assigned, and any
other name is new. The code reads the tuple once, so `a, b = b, a` swaps.

`tuple(f(n, x) for n, x in enumerate(xs, start))` builds the `tuple[T, ...]` of the results for the
numbered elements of `xs`. `start` is an `int` expression, and without it the numbers start at 0.
The code calls `InductiveLean.Python.listMapFrom`. Apply
`wp_listMapFrom encoding resultEncoding relation frame closure start models ?hClosure`, where
`relation number element result` relates each element, its number and its result. `?hClosure` is
the spec of the closure for the element after `processed`, whose number is
`start + processed.length`: `intro processed element remaining hSplit`, and then apply the callee's
spec to that number. The conclusion is `MapFrom relation start models results`, from which
`MapFrom.length_eq` gives the number of `results`.

A postcondition that holds a tuple of a list literal does not unify with the literal that the code
builds, so a result that is a list or contains one needs the lemmas `tupleVal_nil` and
`tupleVal_cons`. Instantiate the postcondition, rewrite it, and apply it:

```lean
  ispecialize Hpost $$ %([(first, second), (second, first)])
  isimp only [pairVal, tupleVal_nil, tupleVal_cons] at Hpost
  iapply Hpost
  itrivial
```

## Module constants without an annotation

A module constant whose value is a literal needs no annotation: `KEY = "account"`, `LIMIT = 3`,
`DEBT = -5` and `ON = True` have the types `str`, `int`, `int` and `bool`. Any other value needs an
annotation, as in `LIMITS: tuple[int, ...] = (1, 2)`. Such a constant lowers as an annotated one
does, to `N.KEY.model` and `N.KEY`. In a proof, run `simp only [N.KEY, N.KEY.model]` to unfold it.

## Externals

An external is a function that the code calls and that the proofs assume a spec for. Use one for
code that pyleanc cannot lower, such as an HTTP call, a storage call or a function that uses floats,
where a proof needs only what the function guarantees.

These calls are externals:

- **A function named in `external`.** It has a body, but pyleanc checks only its signature. It
  neither reads nor lowers the body, and it does not reach the functions that only the body calls.
  Nothing checks the body against the spec, so the spec is an assumption about that body. A root
  may be an external.
- **A method of a `Protocol` class.** A call `x.m(...)`, where `x` is a value whose annotated type is
  a `typing.Protocol` class `P` in module `n`, is a call of the external `n.P.m`, with `x` as its
  first argument (`self`). No `external` entry names it. A value of a `Protocol` class is opaque: its
  model is `Val`, the value itself. The method's body must be `...`.
- **A library function that pyleanc lists**, such as `print`. A call of any other library function
  stays an error: name the function that calls it in `external`.
- **The validation of a Pydantic model.** `M.model_validate(x)` and `M.model_validate_json(text)`,
  as [Pydantic models](#pydantic-models) describes. No `external` entry names them.

Code may call an external as a statement when it returns `None`: `ledger.note("done")` or
`print("done", n)`. Only an external may return `None`, and the call cannot be used as a value. Code
can call an external but cannot use its name as a value, such as by passing it to another function.

For each unit that has externals, the generated files are as follows.

- `Code.lean` declares a class `N.Impls` with one field for each external, named by its Python
  name (`«externals.fee»`, `«externals.Notifier.floor»`). `def N.E [Impls] : Val` reads `E`'s field.
  A unit that calls `print` extends the shared class `Standard.print.Impls`. Definitions and
  theorems that reach an external take `[Impls]`, so a theorem holds for every implementation.
- `Triple/<N>/Triples.lean` includes the line ``-- Assumption: `E` (path.py:line) meets its spec.``
  for each external. Specgen's report lists it. The file declares `E.Pre`, `E.Post`, `E.triple` and
  `E.tripleAt f`, which is the same triple for any function value `f`. A method's `Pre` starts with `self`. An external
  that returns `None` has no `ret` in `Post`.
- `Spec/<N>/E.lean` is a stub. Write `E`'s spec like any other function's. Its doc comment says that
  nothing proves it. A method of `P` in module `n` has the files `Triple/n/Triples.lean` and
  `Spec/n/P/m.lean`.
- There is no `Proof/` file for an external.
- A theorem that reaches an external takes a hypothesis `h_E : E.spec`. `F.wp_proof` takes one for
  each external that `F` calls, and `F.wp` takes one for each that `F` reaches, through its callees:
  `charge.wp [Impls] (h_fee : externals.fee.spec)`. Two externals with one short name get their
  module's names in the hypothesis, such as `h_externals_Notifier_floor`.

`print(a, b)` calls the shared external `InductiveLean.Python.Standard.print` with one argument,
the tuple of the values. Its spec is `True`, so a proof takes `h_print` and applies it to the list of
values: `wp_apply (h_print [_, intVal count])`. InductiveLean writes the shared declarations once,
so no unit has a triple or spec file for `print`. Instead, `Code.lean` of a unit that calls `print`
has the line ``-- Assumption: `print` (InductiveLean.Python.Standard.print) meets its spec.``, next
to the class `Impls`, so specgen's report lists it.

Nothing proves an external's spec, so keep it as weak as the proofs allow. An unsatisfiable spec,
such as one with `ensures` set to `False`, would make every theorem that takes it vacuous. To show
that a spec can be met, write a stand-in function and prove that it meets the spec through
`tripleAt`:

```lean
def externals.fee.standIn : Val := il_val% λ amount, amount + #(.int 30)

theorem externals.fee.standIn_triple :
    externals.fee.tripleAt (hlc := hlc) (GF := GF) externals.fee.standIn
      externals.fee.requires externals.fee.ensures := by
  intro amount
  iintro %post %hRequires Hpost
  unfold externals.fee.standIn
  wp_pures
  imodintro
  iapply Hpost
  ipureintro
  simp only [externals.fee.requires] at hRequires
  simp only [externals.fee.ensures]
  omega
```

Build the instance with `@Impls.mk` when the unit extends a shared class, which comes first:
`@Impls.mk Standard.print.standInImpls fee.standIn …`. Write `letI := externals.standInImpls` in the
proof of a theorem that uses `F.wp` at the stand-ins, as well as in its statement.

## Exceptions

An exception class is a class under the source root with one base class, which is `Exception` or
another exception class under the source root, and a body of a docstring, `pass` or `...`. Code may
`raise C` or `raise C(...)`, and may catch with `try`, `except C`, `except (A, B) as e`,
`except Exception` and `finally`. `except C` catches `C` and its subclasses, as in Python, and the
first clause that matches runs. An exception that no clause catches passes to the caller. A bare
`raise`, or `raise e` for the `as` name of the enclosing clause, raises the caught exception again.

The model of an exception is its class. `raise C(arguments)` runs the arguments, for their effects,
and then drops them: the exception keeps no message, so a spec cannot say anything about one. The
name `e` of `except C as e` has the model `Val`: code may pass it to an external or raise it again.

`Types.lean` declares the type `Raised` for a unit that raises or catches:

```lean
inductive Raised where
  | Rejected      -- a constructor for each exception class that the code names,
  | Overdrawn     -- and for each subclass of one that a module that pyleanc reads defines
  | other         -- any other exception
```

`other` is an exception whose class is a subclass of `Exception` and is neither a class in `Raised`
nor a subclass of one. An exception from a library is one. A spec may say `other` only for such an
exception. The assumption that an external meets its spec also says that it raises no exception that
the spec does not allow.

A function that can raise has a result that is `injl value` for a return and `injr exception` for a
raise. It can raise when it raises a class that no clause around the raise catches, or calls a
function that can, or calls an external in `throws`. A function that can't raise keeps the spec and
the Lean of any other function. A function that can raise gets a third condition, after `ensures`:

```lean
/-- It raises `Rejected` for an amount that is not positive. -/
@[simp] abbrev require_positive.throws (s : require_positive.Thrown) : Prop :=
  s.old.amount ≤ 0 ∧ s.thrown = .Rejected
```

`F.Thrown` has `old`, the arguments, and `thrown : Raised`. `F.triple` takes `F.throws` after
`F.ensures`, and the stub's `throws` is `True`, which allows a raise whenever `requires` holds. Say
which inputs raise and which class. A function that catches a class that its callee raises does not
need a `throws` for it: when a callee's spec says that it raises only `Rejected` and the caller
catches `Rejected`, the caller's `throws` is `False`.

An external in `throws` has `E.tripleAt f requires ensures throws`, and its spec says when it raises
and what. A stand-in that raises is proved through `tripleAt` like any other. For a call of a
function that can raise, match the result as a sum:

```lean
wp_apply (wp_withdraw balance amount) $$ []
  with %outcome (⟨%ret, %rfl, %hEnsures⟩ | ⟨%thrown, %rfl, %hThrows⟩)
· itrivial
· wp_pures                       -- it returned `ret`
  …
· wp_pures                       -- it raised `thrown`; `cases thrown` decides each clause's test
  …
```

A function that raises ends in `iapply Hpost; iright; iexists Raised.Rejected` (after `imodintro`
when the goal needs it), and one that returns ends in `ileft; iexists ret`.

`try` lowers to `tryCatch`, and `finally` to `tryFinally`. Prove them as in the TypeScript skill:

```lean
wp_bind (&tryCatch _)
iapply wp_tryCatch
wp_pures
wp_apply (wp_withdraw balance amount) $$ []
  with %outcome (⟨%ret, %rfl, %hEnsures⟩ | ⟨%thrown, %rfl, %hThrows⟩)
· itrivial
· wp_pures
  iapply wp_catch_post_return    -- the body returned: `_execute`, `_break`, `_continue`
  imodintro
  iapply wp_exceptionDoTagged_return   -- or `wp_exceptionDoThrows_return`
  …
· wp_pures
  iapply wp_catch_post_throw     -- the body raised: the clauses run on the exception
  imodintro
  cases thrown                   -- then `wp_pures` runs the first clause that catches
  …
```

`wp_tryFinally` takes the body and the `finally` block, and ends with `wp_finally_post_execute`, which
keeps the body's outcome, or `wp_finally_post_return`, `_break` or `_continue`, which replace it. A
raise in the body runs `finally` and then goes on. A `for` loop needs no rule for a raise: the loop
passes it on as it passes a `return`.

A call of a function that can raise may not stand where Python runs it only sometimes: the right
side of `and` and `or`, a branch of a conditional expression, or the body of `any` and `all`. Assign
the call to a local first.

## Tasks and locks

An `async def` lowers, as a function or a method. Code awaits a call of one with `await f(...)`,
which runs `f` in the same task with no switch. Code awaits a method of a `Protocol` that is
`async def`, or an `async def` that `external` names, with `await e(...)`: the external is called
and returns a future that a thread of its own settles, and the task gives up the turn until then.
Other tasks may run meanwhile, and which one runs next is not specified. Each call of an `async def`
has to be awaited at once. `asyncio.Lock()` builds a lock, and `async with lock:` acquires it, runs
the body and releases it, also when the body raises or returns.

A function that is an `async def`, builds a lock, or calls one that does takes the event loop as its
first argument, `loop'`. It has `F.triple γ I requires ensures`: `γ` names the loop, `I` is the state
that its tasks share, and `requires` and `ensures` are assertions:

```lean
∀ (loop' : Val) (self : Counter),
  {{ isLoop γ loop' I ∗ hasTurn γ ∗ I ∗ requires ⟨self⟩ }} il(&bump &loop' &(Counter.val self))
  {{ (ret₁ : Int), RET intVal ret₁; hasTurn γ ∗ I ∗ ensures ⟨⟨self⟩, ret₁⟩ }}
```

The caller has the turn `hasTurn γ` and `I` before and after the call. A call that awaits gives them
up while it waits, so what a proof knew about `I` before an await does not carry across it. What it
holds apart from `I` does: its own ghost state, persistent facts such as `isAsyncLock`, and inside
`async with` the lock's resource and `lockHeld lockName`. The stub's `requires` and `ensures` are
`iprop(True)`, and `F.spec` is `∀ γ I, F.triple γ I F.requires F.ensures`. To say what a lock
guards or what a store holds, give the conditions arguments for the ghost names and quantify over
them in the spec:

```lean
@[simp] abbrev bump.requires (turnName lockName registerName : GName) (flagNames : Bool → GName)
    (taskIndex : Bool) (s : bump.Pre) : IProp GF :=
  iprop(isAsyncLock turnName lockName s.self.lock (Rc registerName flagNames) ∗
    storeInv registerName s.self.store ∗ gv (flagNames taskIndex) false)

abbrev bump.spec : Prop :=
  ∀ turnName shared lockName registerName flagNames taskIndex,
    bump.triple (GF := GF) turnName shared
      (bump.requires turnName lockName registerName flagNames taskIndex)
      (bump.ensures flagNames taskIndex)
```

A constructor that builds a lock needs the resource that the lock guards, so its `requires` is that
resource and its `ensures` is `∃ lockName, isAsyncLock turnName lockName s.ret.lock resource`. A
call that can raise has a third condition, as in [Exceptions](#exceptions).

An external that code awaits has `E.tripleAt f requires ensures` with assertions as well, and it
returns a future: `{{ requires }} il(&f &args) {{ fut, RET fut; canAwait fut Q }}`, where `Q` says
what the future holds. `E.spec` is `E.triple E.requires E.ensures`, and a client who needs state
quantifies over ghost names as above. The external does not take the loop or the turn, and its
future holds the result `value` when it is not in `throws`, or `injl(value)` or `injr(exception)`
when it is. An external in `throws` may raise `CancelledError`, the constructor of `Raised` after
`other`. No `except Exception` catches it, and a `finally` block still runs. The model has no other
cancellation.

A proof of a function that awaits applies the external's spec and then waits for its future:

```lean
-- `Hfuture : canAwait future Q`
wp_apply (h_get registerName registerValue self.store) $$ [Hregister] with %future Hfuture
-- `wp_awaitFuture` takes `isLoop`, `hasTurn turnName` and `shared`
wp_apply (wp_awaitFuture turnName loop future shared _) $$ [Hturn Hshared Hfuture]
· iframe Hloop Hturn Hshared Hfuture
-- `Q awaited`; `shared` is given back
iintro %awaited ⟨Hturn, Hshared, %returned, %rfl, %hEnsures, Hregister⟩
```

`await f(...)` of an `async def` needs no rule: apply `f`'s spec at the same `turnName` and
`shared`. For `async with`, `wp_acquireLock turnName lockName loop lock shared resource` gives
`hasTurn turnName ∗ shared ∗ resource ∗ lockHeld lockName`. The release is in a `finally` closure,
so use `wp_tryFinally` and `wp_releaseLock turnName lockName lock resource`, which takes
`hasTurn turnName ∗ resource ∗ lockHeld lockName`, and finish with `wp_finally_post_execute`. To
turn `resource`, a definition, into its parts and back, write a lemma for each direction, because
`unfold` would unfold the lock's `isAsyncLock` fact too. A driver in Lean starts tasks with
`wp_spawnTask` and waits for them with `wp_awaitFuture`. To show that a run returns, use `#returns`
from `InductiveLean.StateMachine.Eval.Command` on the driver at the stand-ins.

Prove that a stand-in meets an awaited external's spec through `tripleAt`. The stand-in makes a
future and settles it in a thread of its own:

```lean
def get.standIn : Val := il_val%
  λ st, let fut := &newFuture #(); fork(let v := !st; &settleFuture fut v); fut
```

and the proof uses `wp_newFuture`, `wp_fork` and `wp_settleFuture`. Assume what the runtime has to
do: the unit's `Code.lean` has `-- Assumption:` lines that say that the runtime runs the tasks on
one event loop and switches only at an await, that `asyncio.Lock` behaves as its model, and that it
does not cancel a task at an await of an external that `throws` does not list.

An `await` may not stand where Python runs it only sometimes: the right side of `and` and `or`, a
branch of a conditional expression, or the body of `any` and `all`. Assign it to a local first.

## Python proof patterns

- **Results of a named type.** Pass the result's model: `iapply Hpost $$ %(.Deny ⟨.INACTIVE⟩)` or
  `iapply Hpost $$ %(some model)`. For `int`, `bool`, and `str` results, `iapply Hpost` finds the
  model.
- **Branches.** Include `_root_.decide_true` and `_root_.decide_false` in the `simp only` call.
- **Case splits.** For an enum, union, or optional parameter, run `cases x` after `wp_pures`. After
  `cases b` on a `bool`, run `simp only [Bool.not_false]` (or `Bool.not_true`) before `wp_pures`.
- **Union members.** `case C() as c:` binds `c` to the member's value. When matching a name with
  `case C():`, the name has type `C` inside the case. If the case reads the name, the code binds it
  to the member's value. A parameter that the function reassigns is not narrowed.
- **Enum equality.** For `a == b` on two unknown enum values, add `have := PyEq.compareSafe
  (enc := Plan.val) a b` before `wp_pures`. Then run `rw [PyEq.beq]` to turn the result into
  `decide (a = b)`.
- **Calls.** Use `wp_apply (wp_G x y) with %result %hResult` to apply the callee's spec. Prove its
  `requires` with `ipureintro`; `hResult` gives the callee's `ensures`.
- **Externals.** Use `wp_apply (h_fee amount) with %fee %hFee` the same way. For an argument that
  is a string literal, write `_` for its model:
  `wp_apply (h_notify notifier _) $$ [] with %hNotified`. After a call statement, run `wp_pures`
  before the next call.
- **Built-ins.** `wp_apply wp_builtinAbs`, `wp_builtinMin`, `wp_builtinMax`, `wp_listLength`,
  `wp_listAppend`, `wp_listMem intVal element models`, `wp_listAll`, `wp_listAny`.
- **`all` and `any`.** Use `wp_listAll intVal predicate iprop(True) _ models ?hClosure`. Write
  `predicate` as the code computes the generator's expression (for example,
  `fun value => !decide (value ≤ 0)` for `v > 0`). Prove `?hClosure` for one element, then relate
  `predicate` to the spec's condition in the pure goal.
- **`for` loops.** Apply `wp_listForIn` with an invariant over the elements processed so far:

```lean
  wp_alloc sumCell with HsumCell
  wp_pures
  wp_apply (wp_listForIn intVal values _
    -- the invariant after the elements `processed`
    (fun processed => iprop(sumCell ↦ some (intVal processed.sum)))
    iprop(False)                                     -- after `break`, if any
    (fun _ => iprop(False)) ?body)                   -- after `return v`, if any
    $$ [HsumCell] with %outcome (⟨%hOutcome, (HsumCell | %hFalse)⟩ | ⟨%returned, -, %hFalse⟩)
  case body =>
    intro processed element remaining hSplit         -- `values = processed ++ element :: remaining`
    iintro %bodyPost HsumCell HbodyPost
    wp_pures
    wp_load
    wp_pures
    wp_store
    iapply HbodyPost
    iapply wp_forIn_post_do                          -- or `_continue`, `_break`, `_return`
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Int.add_zero]
    iexact HsumCell
  · simp only [List.sum_nil]                         -- the invariant before the first element
    iexact HsumCell
  · subst hOutcome                                   -- the loop finished; continue after it
    …
```

  A loop over a module constant takes the constant's model (`LIMITS.model`) and the row type's
  encoding (`Limit.val`). With an early `return`, the third predicate describes the returned value.
  After the loop, use `obtain` on it and run `subst hOutcome`.

## What a Python proof covers

- Python `int` and Lean `Int` are both unbounded. Strings are code points in both.
