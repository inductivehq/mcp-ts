# TypeScript

Read [common.md](common.md) first.

## Proof authoring

Prove the behavior of the compiler-generated program. Use its definitions and triples to state
properties of the actual return value, state changes, or effects. Prove those properties using the
lowered code and lemmas about it.

Do not write or extend a hand-translated Lean copy of TypeScript implementation logic. This
includes partial copies and helpers used only in supporting proofs. Keep existing copies out of
new or revised specs and proofs. For example, state which rows appear in the returned view and in
what order. Write a predicate that reads those rows from the actual view tree.

Use predicates, projections, and mathematical definitions that express the required behavior. For
claims over runs, derive an abstract machine from accepted intent and prove that the lowered entry
points follow it. See [the state machine guide](machines.md). Report the precise coverage gap when
the tooling cannot verify the full claim.

- **Frame unrelated record fields.** Keep authored specs, storage/database contracts, and payload
  codecs framed over untouched fields rather than fixing closed field lists or full-row encodings.
- **Avoid hardcoded replay chunk or slice counts.** Verify behavior through compositional specs and
  abstract transition bounds rather than authored `*.Replay.Plan` modules with hardcoded step,
  chunk, or slice counts. Any unrelated edit shifts compiled step counts and breaks fixed slice
  divisions.

## Functional core and narrow boundaries

Keep behavior covered by intent cards inside pure TypeScript functions that `tsleanc` lowers
directly, and keep platform boundaries thin:

- **Domain core.** Put calculations, thresholds, timestamp comparisons, state transitions, and
  display-state selection in pure functions reachable from `roots`, using integer numbers, strings,
  unions, arrays, and plain interfaces/types.
- **SQL, D1, and runtime I/O.** Keep `D1Database.prepare`, `fetch`, Hono handlers, and clocks (such
  as `Date.now()`) in thin boundary callers or `external` helpers. Read and write raw columns and
  timestamps in SQL instead of embedding business thresholds or SQLite date arithmetic (like
  `julianday('now')`) in SQL strings, and pass fetched rows and timestamps into lowered functions.
- **UI styling boundaries.** Return explicit semantic state keys or token names (such as a
  string-literal union or status field) from lowered TypeScript functions and map them to styles at
  a declared trusted boundary rather than hiding state logic in CSS selectors or stylesheets.

## Configuration

```toml
[[lean.emit]]
roots = ["src/accounts.ts"]
tsconfig = "tsconfig.json"
out = ".inductive/lean/Accounts"
module = "Accounts"
umbrella = false
```

`tsleanc` type checks the roots and every module they import. It reads compiler options from
`tsconfig`, falling back to the `tsconfig.json` nearest to the first root, or to strict defaults. It
ignores the config's file lists.

`tsleanc` lowers these reached declarations in any module of the program:

- each root's exported functions and constants
- every function they call or use as a value
- every module constant they read

It neither checks nor lowers any other declaration, so a module can also hold code outside the
subset. A reached function without a TypeScript body is an [external](#externals). So is any reached
call to a global from TypeScript's standard library or a global declaration file.

An entry may also set these keys:

| Key                                            | Meaning                                                                                                                                                                                                                                                                 |
| ---------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `opaque = ["src.accounts.f"]`                  | Give these reached functions a spec that requires `False` ([Opaque functions](#opaque-functions))                                                                                                                                                                       |
| `external = ["src.client.post"]`               | Treat these reached functions, arrow-function module constants, or classes as externals and check only their signatures ([Externals](#externals))                                                                                                                       |
| `turn = ["src.app.Runtime.run"]`               | Allow values of these function types to start or await tasks ([Function values that start tasks](#function-values-that-start-tasks))                                                                                                                                    |
| `realm = ["crypto", "src.app.fetchStep"]`      | Give each realm its own platform objects by passing the realm's global object as an argument to these globals and externals ([Realm calls](#realm-calls))                                                                                                               |
| `byArgument = ["JSON.stringify_1:value"]`      | Split this external into one external per static argument type passed to this parameter (such as `JSON.stringify_1_of_Snapshot`), whose triple takes the argument at that type's model ([Externals named by an argument's type](#externals-named-by-an-arguments-type)) |
| `shared = ["src.jobs.Job"]`                    | Allow code to change objects of these object types through any reference ([Shared objects](#shared-objects))                                                                                                                                                            |
| `throws = ["src.client.post"]`                 | Mark these externals as able to throw: callers check the result, and the spec states when they throw ([Throws](#throws)). The standard library's `JSON.parse` and URI functions already throw                                                                           |
| `identity = ["src.draft.Draft"]`               | Give these object types an identity so they can be keys in a `WeakMap`, `Map`, or `Set` ([Objects as keys](#objects-as-keys))                                                                                                                                           |
| `library = true`                               | Emit a unit that other units can use ([Libraries](#libraries))                                                                                                                                                                                                          |
| `uses = [".inductive/lean/Core/Library.toml"]` | Use these libraries instead of lowering their files                                                                                                                                                                                                                     |
| `umbrella = false`                             | Skip writing `<out>.lean`, so that you can write the library's root file yourself ([Root files](common.md#root-files))                                                                                                                                                  |

## Names

A file's namespace `N` comes from its path relative to the project directory, without `.ts` or
`.d.ts`. The project directory is the directory containing the active `tsconfig.json`, or the first
root's directory if none is used. Each path segment keeps the directory's or file's own name, with
any segment that is a Lean keyword or not a plain Lean identifier escaped with `«»`. For example,
`src/accounts.ts` becomes `src.accounts`, and `shared/todo-view.ts` becomes `shared.«todo-view»`.
Write names the same way in `verification-targets.toml`, such as `shared.«todo-view».save`.

Files outside the project directory or inside `node_modules` are named after their package: the name
from the nearest parent `package.json` (without its scope), followed by the file's path inside the
package (without a leading `src/`). Globals from the standard library or a global declaration file
keep their own path: `crypto.randomUUID()` calls `randomUUID` in namespace `crypto`.

`Types.lean`, `TypeLemmas.lean`, `Code.lean`, and `Link.lean` use full names in namespace `M`, such
as `src.accounts.deposit`. `Triple/`, `Spec/`, and `Proof/` files open namespace `M.N`, so they use
short names like `deposit.Pre` and `Account.own`.

## Models

Each TypeScript value maps to a Lean model, which the conditions see:

| TypeScript                                                                                                                                                                       | Model                                                                                                                                                     |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `number`                                                                                                                                                                         | `Int`; numbers are unbounded integers                                                                                                                     |
| `boolean`                                                                                                                                                                        | `Bool`                                                                                                                                                    |
| `string`                                                                                                                                                                         | `List UInt16`, its UTF-16 code units; length is `(s.name.length : Int)`                                                                                   |
| `"list" \| "board"`                                                                                                                                                              | `List UInt16`; a named union `U` gets `U.valid s`, stating that `s` is one of the literals                                                                |
| `T \| null`, `T \| undefined`, `note?: T`, `options?: T`                                                                                                                         | `Option` of `T`'s model                                                                                                                                   |
| `T \| null \| undefined`, `start?: number \| null`, when `T` is a number, boolean, string, or opaque                                                                             | `Option (Option T.Model)`: `none` is `undefined`, and `some none` is `null`                                                                               |
| An opaque type: an object type declared by the standard library or a package's declaration files, such as `HTMLElement`                                                          | `Val`, the value itself                                                                                                                                   |
| An object type declared in a global declaration file (one without `import` or `export`), such as the `worker-configuration.d.ts` that Wrangler writes                            | `Val`, as an opaque type                                                                                                                                  |
| `unknown`, such as a rejection's reason                                                                                                                                          | `Val`, as an opaque type; code cannot compare it, and an object, array, or function cannot become one                                                     |
| An object type `T`                                                                                                                                                               | Structure `T.Model`, with one field per TypeScript field                                                                                                  |
| A type literal or intersection, such as `charge: { membership: number }` in `HoldJSON`                                                                                           | Structure named after where it appears, such as `HoldJSON.charge.Model`                                                                                   |
| A union of object types `U` with a string or boolean discriminant                                                                                                                | Inductive `U.Model`, with one constructor per member (named after its literal, such as `true`/`false` for a boolean tag) taking the member's other fields |
| A union of object types `U` without a string or boolean discriminant, where each member has a required field that no other member declares, such as `Job \| { release: string }` | Inductive `U.Model`, with one constructor per member (named after that field); `U.own` also holds the tag cell `in'`, which identifies the member         |
| `T[]`                                                                                                                                                                            | `List` of `T`'s model                                                                                                                                     |
| `Readonly<T>`                                                                                                                                                                    | `T`'s model; on an external's parameter, see [Externals](#externals)                                                                                      |
| `Map<K, V>`, with `K` a string, number, or boolean                                                                                                                               | `JsMap K.Model V.Model`: a `List` of `Option (K.Model × V.Model)` storing entries in insertion order, where `none` is an entry emptied by `delete`        |
| `Set<K>`, with `K` a string, number, or boolean                                                                                                                                  | `JsSet K.Model` (`JsMap K.Model Unit`): entries in insertion order, where `none` is an entry emptied by `delete` or `clear`                               |
| `Record<K, V>`, as a module constant's type                                                                                                                                      | `List (List UInt16 × V.Model)`: each key paired with its value's model, in source order                                                                   |
| `(counter: Counter) => Counter`                                                                                                                                                  | A relation: `Counter.Model → Counter.Model → Prop`                                                                                                        |
| `() => number`, `(n: number) => void`                                                                                                                                            | `Int → Prop`, and `Int → Unit → Prop`; a `void` result has model `()`                                                                                     |
| A type parameter                                                                                                                                                                 | A model type variable: `σ` for the first, `τ` for the second, and so on                                                                                   |

For example, `{ kind: "home" } | { id: string | null; kind: "item" }` produces `.home` and
`.item id`. Specs write string literals as code units, so `"done"` is `[0x64, 0x6F, 0x6E, 0x65]`.
Use `Int.tmod` for TypeScript's `%`, which keeps the dividend's sign.

A named object type that belongs to a union shares the union's model, so values keep their model
when used as the union: `abbrev ButtonNode.Model σ := Node.Model σ`. The same applies to a named
union whose members are all named members of a larger union.

A type literal or intersection, such as `SandboxIDs & { snapshot: SandboxSnapshot }`, is named after
where it appears:

- `T.f` for a field `f` of `T`
- `f.x` for a parameter `x` of `f`
- `f.ret` for `f`'s result
- `G.A` after the name of the place holding `G<…>`, for its type parameter `A`
- `f.g.A` for a type argument of a call to `g` inside `f`

Like an interface, it gets a model, an `own` predicate, `wp_alloc`, and `toPermCells` under that
name. Within one file, two type literals with the same shape are one type (named by the first), so
values pass between them unchanged. Literals in different files are separate types: unfold one
predicate and build the other. An intersection has the fields of each member in order.

## TypeScript spec files

`F.Post` contains `old : F.Pre`, one field per object or array parameter that `F` writes (holding
its post-call model), and `ret` for a non-void result. Read-only parameters keep their model, so
conditions access them as `s.old.x`.

Before and after the call, `F.triple p requires ensures` holds every written object parameter
exclusively and every other object parameter with permission `p`. An object result is a new object
with permission `p`. `F.triple` takes `p` only when `F` has a read-only object parameter or an
object result. When a `return` in `F` returns a parameter `q` of the result's type,
`F.tripleReturning.q` is the same triple except that the result is `q` and no new object is held.

Here is an example for `function transfer(from: Account, to: Account, amount: number): void`, which
writes both accounts. Keep `transfer.spec` inside the stub's `section`, which declares `GF`:

```lean
@[simp] abbrev transfer.requires (s : transfer.Pre) : Prop :=
  0 ≤ s.amount ∧ s.amount ≤ s.from.balance

@[simp] abbrev transfer.ensures (s : transfer.Post) : Prop :=
  s.from.balance = s.old.from.balance - s.old.amount ∧
  s.to.balance = s.old.to.balance + s.old.amount

abbrev transfer.spec : Prop :=
  transfer.triple (GF := GF) transfer.requires transfer.ensures
```

When `F.triple` takes `p`, choose it as follows:

- `∀ p, F.triple (GF := GF) p …` when the proof works for both permissions. This holds when `F` only
  reads its object arguments and builds new objects.
- `F.triple .frozen …` when `F` may return an argument or a module constant's value, or put one in a
  new object. Only frozen objects can be held twice, and objects inside other objects are always
  frozen.
- `F.triple .exclusive …` when the proof needs exclusive access, such as when a caller writes the
  result.

One `p` covers every read-only object argument and the result, so a function reading a frozen
argument cannot promise an exclusive result. To narrow a spec, write `F.spec` as any proposition—for
example, combining the generated triple with another triple for a case it does not cover, such as
two parameters aliasing the same object.

- **Field-level and framed record specs.** Write `requires` and `ensures` over the fields a
  function actually constrains (`s.ret.title = …`) or with named record updates
  (`{ s.old.todo with status := … }`) rather than positional `⟨…⟩` destructuring or whole-record
  literals over uninspected fields. In authored Lean contracts, codecs, and database stand-ins, use
  per-field points-to predicates (`(location .ₗ "field") ↦{fraction} some value`), partial readers
  (`objField_get` and `arrayField_get` from `InductiveLean.TypeScript.Reads`), or an explicit
  object frame hypothesis (`frame : IProp GF`) quantifying over remaining fields instead of closed
  field lists or hardcoded full-row/JSON encodings over columns the contract does not inspect.
  Adding an optional or computed field to a TypeScript interface then preserves existing specs.

## Objects and permissions

An object is a heap block with an identity cell and one cell per field of its type, named by the
field. Each object type `T` has one predicate, `T.own (p : Perm) (v : Val) (m : T.Model)`: `v`
points to an object whose fields have the values in `m`.

- `.exclusive` holds each cell whole, allowing reads and writes.
- `.frozen` holds a read-only share of each cell. Any number of holders can share it, so
  `T.own .frozen v m` is persistent (`T.own_persistent`).

Objects and arrays inside an object are always frozen regardless of `p`, so a new object can point
to parts of an older one. `T.own` gives each such field an `∃ w`, its cell, and a frozen fact about
`w`, named in patterns as `⟨%itemValue, HitemField, #Hitem⟩`. A field whose type is a string-literal
union carries its `valid` fact.

For a union of object types, `U.own` matches on the model's constructor, so unfold it with
`simp only [U.own]`. On a union without a discriminant, `"k" in m` reads the tag cell `in'`, so a
proof cases on the model, and the tag cell distinguishes members just like a discriminant cell. A
value of type `U | null` or `U | undefined` uses `nullable`: `null` or `undefined` for `none`, and
`U.own` for `some`.

These lemmas build objects. Each member `M` of a union `U` has its own `U.M.wp_alloc` and
`U.M.toPermCells`:

- `T.wp_alloc` allocates the object with an exclusive identity cell and one cell per field. The
  literal sets each listed field and stores `undefined` in each omitted optional field.
- `T.toPermCells p` turns the identity cell and initialized field cells into `T.own p`. Nested
  objects and arrays must be frozen, so each one's frozen fact follows its cell:
  `Panel.toPermCells permission $$ HpanelObject HitemCell Hitem HopenCell HtitleCell`.
- `T.toPerm p` converts an exclusive object to permission `p` (`cell_toPerm` does the same for a
  single cell). Freezing permanently gives up write access, so no proof exists for a function that
  writes to a frozen object.

`tsleanc` treats a parameter as written when code assigns, `++`s, or `--`s one of its fields,
`push`es onto it, or passes it to a callee position that writes it (including through a local that
may hold it). When `tsleanc` cannot tell what a value holds, it counts every object parameter as
written. It rejects writes to values it can see are nested, because nested values are frozen: a
field, an array element, the result of `find`, a `for…of` variable, a callback parameter, a module
constant, or a local set from any of these. As a result, a `reduce` callback builds a new value
(such as `[...rows, row]`) instead of pushing onto the accumulator.

An object literal can spread an object, as in `{ ...app.page, visits: app.page.visits + 1 }`. It
reads each field of the new object from the source unless a later part sets it, so a proof needs
only `T.wp_alloc`, loads, stores, and `T.toPermCells`. The source's type must be an object type
(such as an interface, type alias, or union member narrowed by a `switch` case). A literal's first
part may also spread a multi-member union, as in `{ ...node, children }`. The literal then reads the
discriminant and branches on it; case-split on the source's model and use each member's `wp_alloc`
and `toPermCells`.

A conditional spread, such as `...(todo.description === undefined ? {} : { description })`, lowers
to an `if` that stores the chosen branch's fields, so split on the condition in the proof. Any field
omitted by a branch is stored as `undefined` before the parts run, unless another part always sets
it. A spread whose type lacks a field keeps whatever value an earlier part set for that field.

`tsleanc` rejects these spreads:

- a union after another part, such as `{ key: k, ...node }`
- a part after a union spread that sets the discriminant, such as `{ ...node, kind: "text" }`
- a non-object value, such as an array or `T | undefined`
- a type lacking a field of the new object that no part sets
- a type with an optional field that an earlier part may also set, unless a later part sets that
  field

## Arrays

An array is one heap cell holding a list. `arrayAt l dq P ms` states that cell `l` holds, with
fraction `dq`, a list whose elements have models `ms`. `dq` is `DFrac.own 1` for the whole cell or
`DFrac.discard` for a frozen, read-only share. `P` describes each element: `intElem`, `strElem`,
`valueElem`, or `validElem` for values, and `T.own .frozen` for objects.

An array parameter is the `Loc` of its cell, passed to `F` as `#(.loc xs)`. The triple holds any
array that `F` pushes onto at `DFrac.own 1`, and holds all other array parameters and array results
at `p.dfrac`. `arrayAt_toPerm p` converts a new exclusive array to permission `p`, just as
`T.toPerm` does for objects.

The rules live in `InductiveLean/TypeScript/Array.lean` in the InductiveLean directory; its header
lists what `tsleanc` emits for each construct. The rules for `map`, `filter`, `every`, `some`, and
`find` take the callback's spec as a hypothesis, where the callback's result depends only on the
element's model. `wp_arrayMap_frame`, `wp_arrayFilter_frame`, `wp_arrayEvery_frame`,
`wp_arraySome_frame`, and `wp_arrayFind_frame` also pass a persistent frame (such as a frozen object
that the callback reads) into the callback's proof.

- `xs.find(f)` returns the first matching element, or `undefined`. Its model is `ms.find? g`, where
  `g` gives the callback's result from the element's model. Object elements are frozen, so a
  function returning one has its spec at `.frozen`.
- `wp_arrayReduce` tracks the accumulator with a predicate and a model starting at `a₀`. The
  callback's spec computes the next model from the accumulator's model, the element's model, and its
  index, giving result model `foldlIdx g a₀ ms`.
- `xs[i]` uses `wp_arrayGet` when `getIndex? ms i` is `some m`, and `wp_arrayGet_undefined` when it
  is `none`.
- `xs.reverse()` reverses the array in place and returns it. `wp_arrayReverse` takes the array
  exclusively and returns it with model `ms.reverse`. Because it writes the array like `push`,
  `tsleanc` rejects it on an object field's array or a module constant's array.
  `xs.map(f).reverse()` reverses the new array returned by `map`.
- `xs.includes(value, fromIndex?)` checks membership in `string`, `number`, or `boolean` arrays
  (including literal unions) using `===` equality. Use `wp_arrayIncludes` (`decide (value ∈ ms)`)
  for one argument, and `wp_arrayIncludesFrom`
  (`decide (value ∈ ms.drop (includesStartIndex ms.length fromIndex))`) when `fromIndex` is given.
- `xs.join(separator?)` joins `string` arrays (defaulting `separator` to `","`). Use `wp_arrayJoin`
  for `joinStrings separator ms` (returning `""` on `[]`).
- `xs as readonly T[]` widens a readonly source array of literal-union elements to a scalar array
  via `&arrayCopy` and `wp_arrayCopy_widen` (`arrayAt_validElem_widen`).
- String relational comparisons `<`, `<=`, `>`, `>=` compare UTF-16 code units lexicographically via
  `utf16Lt` and `utf16Le` (namespace `Iris.InductiveLang`, in
  `InductiveLean/Lang/Semantics.lean`, with `utf16Lt_trans`, `utf16Le_trans`, `utf16Lt_le_trans`,
  `utf16Le_iff_lt_or_eq`, `not_utf16Lt`, `not_utf16Le`, and `utf16Le_def`—do not unfold `utf16Le`
  alongside `inductivelang_expr_simp`, which includes `not_utf16Lt`).
- String search and indexing (`InductiveLean.TypeScript.StringSearch`) cover UTF-16 operations:
  `startsWith` (`wp_strStartsWith`, `wp_strStartsWithFrom`), `endsWith` (`wp_strEndsWith`,
  `wp_strEndsWithAt`), `includes` (`wp_strIncludes`, `wp_strIncludesFrom`), `indexOf`
  (`wp_strIndexOf`, `wp_strIndexOfFrom`), `charAt` (`wp_strCharAt`), `at` (`wp_strAt`,
  `wp_strAt_some`, `wp_strAt_undefined`), and `s[i]` (`wp_strGet`, `wp_strGet_undefined`,
  `wp_strGet_option`).
- String slicing and splitting (`InductiveLean.TypeScript.StringSlice`) cover `slice`
  (`wp_strSliceTo`, `wp_strSlice`), `substring` (`wp_strSubstringTo`, `wp_strSubstring`), and
  `split` (`wp_strSplit`, `wp_strSplitLimit_toUint32` for any integer `limit` via `toUint32Nat`,
  `wp_strSplitLimit` when `0 ≤ limit ∧ limit < 4294967296`, and `wp_strSplit_undefined`,
  `wp_strSplitLimit_undefined`, `wp_strSplitLimit_limit_undefined`, and
  `wp_strSplitLimit_both_undefined` for runtime `undefined` separator or limit values, returning
  `arrayAt location (.own 1) strElem ...`).
- `String(...)` converts 0 args (`""`), `string`, `number` (via `intToString`), `boolean`, `null`,
  `undefined`, and nullable combinations (`T | null | undefined`, including `null | undefined`) of
  those primitives via runtime `jsToString` (`wp_jsToString_str`, `wp_jsToString_int`,
  `wp_jsToString_bool`, `wp_jsToString_null`, `wp_jsToString_undefined` in
  `InductiveLean.TypeScript.Format`), so runtime `undefined` from `s[i]` becomes `"undefined"`.

A callback can name a function with a body, such as `xs.map(double)`. `tsleanc` lowers it to
`xs.map((x) => double(x))`, so the caller's proof takes `double`'s spec as usual and the callback's
proof applies it. The named function must:

- declare the exact parameters the arrow takes: one for `map`, `every`, and `find`, and two or three
  for `reduce` (optional parameters for extra arguments still count, because JavaScript would pass
  the index to them)
- not write its parameters
- return a `boolean` for `every` and `find`
- not be an external (write `(x) => f(x)` instead)

A callback can also be a function value, such as a parameter `h` or the result of `isPaid(r)` in
`xs.filter(isPaid(r))`. The array method invokes the value directly, so it takes one parameter (the
element), or two or three for `reduce`. A two-parameter value for `reduce` is called via
`λ accumulatorModel elementModel _, h accumulatorModel elementModel`.

Because the value's `fnAt1` relation `R` can allow multiple results while array rules need a single
function `g model`, use `fnAt1_callback hFunctional` (for `map`) or `fnAt1_test hFunctional` (for
`filter`, `every`, `some`, and `find`) to convert `fnAt1` into the callback's spec, given
`hFunctional : ∀ model result, R model result → result = g model`. Pass the `fnAt1` fact as the
frame to the `_frame` rule:

```lean
wp_apply wp_arrayFilter_frame (fnAt1 (Invoice.own .frozen) _ callback _)
  (fnAt1_test (g := isPaid.test _) (fun _ _ hRelated => hRelated)) $$ [Hcallback Hinvoices]
  with %paidLocation ⟨Hinvoices, Hpaid⟩
```

For `reduce`, prove the callback's triple directly: step into the closure and call the value with
`wp_fnAt2` or `wp_fnAt3`. A function that reduces with a function value usually needs a `requires`
clause stating that the value's relation gives one result.

## Maps

A `Map` is one heap cell holding a list of entries, matching ECMAScript semantics: `delete` empties
an entry in place, `set` on a new key appends an entry, and iteration walks the list by index. Its
model is `JsMap`, a list of `Option (key, value)` where `none` is an emptied entry.
`mapAt l dq P ms` states that cell `l` holds entries `ms` with fraction `dq`, value predicate `P`,
and no duplicate live keys (`mapAt_wf`).

A map can be a parameter, local, or result. Its key must be `string`, `number`, or `boolean`, and
its value can be any valid array element type except `null`, `undefined`, a type parameter, or
`unknown`. Any parameter on which the function calls `set` or `delete` is held at `DFrac.own 1`, and
the triple gives its updated model. The rules are in `InductiveLean/TypeScript/Map.lean`, whose
header lists what `tsleanc` emits for each construct. Model functions are `ms.get? k`, `ms.has k`,
`ms.set k v`, `ms.delete k`, `ms.size`, and `ms.entries` (live entries in order).

- `new Map()` allocates the same cell as `[]`: start it with `wp_mapEmpty`.
- `m.get(k)` uses `wp_mapGet`, giving `nullable il_val(undefined) P v (ms.get? k)`. It requires a
  persistent `P`, so a map value is held frozen, as an array element is.
- `m.has(k)`, `m.size`, `m.set(k, v)`, and `m.delete(k)` use `wp_mapHas`, `wp_mapSize`, `wp_mapSet`,
  and `wp_mapDelete`. `set` updates an existing key in place and appends a new one. Re-adding a key
  emptied by `delete` appends it to the end. Because `set` returns the map, it is a statement.
- Rules take the key as `k`, while lowered code holds its encoding. Pass `(k := …)` for literals,
  such as `wp_mapSet (k := [0x61]) …` for `"a"`.
- `delete_at` and `set_at` turn a `delete` or `set` on the key at index `k` into an update at that
  index, which loop proofs need.

`for (const [key, value] of m)` uses `wp_mapForOf`. Because the loop body holds the map, it can
call `set` and `delete` on it:

- The invariant `I k ms` describes the entries `ms` right before reading index `k`.
- On a live entry at index `k`, the body runs and proves `I (k + 1) ms'` for the resulting entries
  `ms'` (which are at least as long as `ms`).
- On an empty entry, the body does not run; `hskip` proves that `I k ms` implies `I (k + 1) ms`.
- The loop visits entries added by the body and skips entries emptied before the loop reaches them.
- It finishes with `I ms.length ms` for the final list `ms`. A body that does not write the map
  returns `ms` unchanged, so a read-only parameter's fraction also works.

## Sets

A `Set` is a map whose entries carry no value. Its cell holds the same list of entries, its model
is `JsSet` (`JsMap K Unit`), and `setAt l dq ss` is `mapAt l dq voidElem ss`. A set can be a
parameter, local, or result, with elements of type `string`, `number`, or `boolean`. Any parameter
on which the function calls `add`, `delete`, or `clear` is held at `DFrac.own 1`, and the triple
gives its updated model. The rules are in `InductiveLean/TypeScript/Set.lean`, whose header lists
what `tsleanc` emits for each construct. Model functions are `ss.has k`, `ss.add k`, `ss.delete k`,
`ss.clear`, `ss.size`, and `ss.keys` (live values in order).

- `new Set()` allocates the same cell as `[]`: start it with `wp_setEmpty`.
- `s.has(k)`, `s.size`, `s.add(k)`, `s.delete(k)`, and `s.clear()` use `wp_setHas`, `wp_setSize`,
  `wp_setAdd`, `wp_setDelete`, and `wp_setClear`. Adding an existing value changes nothing, and
  re-adding a value emptied by `delete` appends it to the end. Because `add` returns the set, it is
  a statement.
- `for (const k of s)` uses `wp_setForOf`, which mirrors `wp_mapForOf` without entry values. Its
  invariant and body follow the same pattern as a map's, using `ss` for the entries.
- `clear` empties every entry while keeping the list's length. An active loop therefore skips the
  emptied entries and visits values added afterward. `m.clear()` on a map behaves the same way,
  using `wp_mapClear` with model `ms.clear`.

## Objects as keys

`WeakMap<K, V>`, `Map<K, V>`, and `Set<K>` compare object keys by identity: two objects with equal
fields are distinct keys. Because models carry no location by default, a type `K` can be a key only
when listed in `identity` in the emit options by its full Lean name. Its model then gains a field
`ident : Loc`, and `K.own p v m` asserts that `v` is `#(.loc m.ident)`. `K.own_ident` extracts this
fact while returning `K.own p v m`, as in
`ihave ⟨Hdraft, %hDraftIdent⟩ := Draft.own_ident permission draft draftModel $$ Hdraft`. A listed
type cannot have type parameters or a field named `ident`. Using an unlisted object type as a key is
an error.

The collection models as `JsMap Loc V` or `JsSet Loc`. It uses the same lowered code and rules as a
regular map or set, keyed by `m.ident`, so specs write expressions like
`s.old.budgets.get? s.old.draft.ident`. The rules live in `InductiveLean/TypeScript/Map.lean` and
`Set.lean`, while `Identity.lean` provides the `JsKey` instance for locations. `WeakMap` has no
iteration, and iterating over a map or set of objects is disallowed.

- `objId_ne_perm` proves that an exclusively held object lies at a different location from any other
  object held in the proof. Apply it (or `objId_ne`) before objects are frozen or returned.
- `T.wp_alloc` allocates the object at a location `l`, and `T.toPermCells` produces the model
  `⟨fields, l⟩`.

## Shared objects

`shared = ["N.T"]` lists object types that code mutates through non-owning references—such as a job
stored in a `Map`, a field of another object, a captured variable, or an aliased parameter. The unit
declaring a type owns its setting, and units using a library inherit the library's list. Without
this setting, writing to a field of an object nested inside another object, or read from a `Map` or
array, fails with an error naming the type.

A value of a shared type is a reference: its model is the object's `Val`, as an opaque value's
model is. A model with a shared field stores that `Val`, so two fields point to the same object when
their `Val`s are equal. The object's fields live in a heap, `H : Heap T.Model`, a finite map from
locations to models.

- `T.heapOwn p H` owns every object in `H` with permission `p`. It expands to the big separating
  conjunction `heapOwn (T.own p) H`. Because each object holds its identity cell, no proof can hold
  the same object twice.
- `H.at r` returns the model of the object referenced by `r` (if present in `H`), and `H.set r m`
  updates it. `Heap.at_eq` converts `H.at r = some m` into `r = #(.loc l)` and `H[l]? = some m`.
- `heapOwn_open hLookup` extracts the object at `l` from the heap and gives a way to put the object
  back with another model. `heapOwn_alloc T.own_objId` inserts a newly allocated
  `T.own .exclusive` into a heap and proves its location is fresh. `Heap.get_insert_self` and
  `Heap.get_insert_ne` read entries after `H.insert`.

A function that does not take the turn lock and whose parameters or result reach a shared type
receives the heap as `heapT` in its `Pre` and holds `T.heapOwn` before and after the call. If the
function writes or allocates a `T` object, it holds the heap exclusively and exposes `Post.heapT`;
otherwise it holds the heap with permission `p`. Because callers pass their entire heap, specs state
which entries change—for example,
`s.heapAccount = s.old.heapAccount.set s.old.account ⟨accountModel.balance + 1⟩`. A spec that reads
a reference through the heap states in `requires` that the heap has it:
`∃ accountModel, s.heapAccount.at s.account = some accountModel`. A `Map<K, T>` models as
`JsMap K Val` with value predicate `valueElem fun value => value`, so `wp_mapGet` yields the
reference and writes go through the heap.

A `Map` stored in a field belongs to its enclosing object, and `T.own p` holds that map with `p`'s
fraction. Calling `set` or `delete` on it writes the enclosing object. Arrays stored in fields stay
frozen.

A function taking the turn lock accesses shared objects through the shared state `I`, whose spec is
written out explicitly. `heapInv heapName (T.own frame .exclusive) heap` bundles the heap with a
ghost map of its locations, and `Alive heapName location` witnesses that `location` has held an
object since allocation. A task holding a reference across an `await` carries
`AliveAt heapName reference` to locate the object again (`aliveAt_mem`), then uses `heapInv_open` to
extract it from `I`'s heap. A new object's `Alive` comes from `heapInv_reserve`, and
`heapInvPending_close` inserts the object.

When a shared object stores a closure in a field, and that closure writes the object, the closure
borrows the state holding the object. The field then uses `fnAtWG F` instead of `fnAtW F`,
delivering `F` as `▷ F` (stripped by the closure's first step). Use `fnAtWG0_intro` through
`fnAtWG3_intro` to prove the fact and `wp_fnAtWG0` through `wp_fnAtWG3` to call it. The shared state
is then a fixpoint:

```lean
def jobsBody (turnName : TurnName) (heapName : GName) (sharedState : IProp GF) : IProp GF :=
  iprop(∃ heap : Heap Job.Model,
    heapInv heapName (Job.own iprop(locked turnName ∗ sharedState) .exclusive) heap)

instance jobsBody_contractive (turnName : TurnName) (heapName : GName) :
    Contractive (jobsBody (GF := GF) turnName heapName) := by
  unfold jobsBody
  exact heapInv_exists_contractive heapName
    (fun frame value model => Job.own frame .exclusive value model)
    (fun value model otherFrame => Job.own_contractive .exclusive value model otherFrame)
    (fun sharedState => iprop(locked turnName ∗ sharedState))

noncomputable def jobsInv (turnName : TurnName) (heapName : GName) : IProp GF :=
  selfInv (jobsBody turnName heapName)
```

`tsleanc` generates `T.own_contractive` for any shared type with such a field. Open the state with
`selfInv_unfold`: `icases (selfInv_unfold _).1 $$ Hshared with HsharedUnfolded`. Any file mentioning
`Alive` needs `variable [GhostMapG GF Loc Unit HeapF]`, which generated `Spec/` files already
include. Generated `Proof/` files declare `variable {heapMap : GhostMapG GF Loc Unit HeapF}`
instead, which a theorem takes only when its statement uses it. If only the proof uses it, put
`[GhostMapG GF Loc Unit HeapF]` in the theorem's own binders. `F.wp` in `Link.lean` takes it only
when its statement or proof uses it.

## Template literals

A template literal concatenates its parts with `++`. A number expression `e` lowers to
`&intToString e`, and `wp_intToString` gives `intToUtf16 n`: the decimal digits of `|n|`, prefixed
with `-` when `n` is negative. For example, `` `item:${index}` `` has the model
`[0x69, 0x74, 0x65, 0x6D, 0x3A] ++ intToUtf16 index`.

## Function values

A function value's model is a relation between its arguments' models and the call outcome,
`Sum β Val`: `.inl rm` when the call returns a result with model `rm`, and `.inr e` when it throws
`e`. The rules live in `InductiveLean/TypeScript/Function.lean`.

- `fnAtT1 P Q f R` states that closure `f` of one argument meets `R`: called with an argument
  described by `P` with model `am`, it returns a result described by `Q` with model `rm` satisfying
  `R am (.inl rm)`, or throws `e` satisfying `R am (.inr e)`. `wp_fnAtT1` produces both cases.
- `fnAtT2` and `fnAtT3` work the same way for two and three arguments. `fnAtT0 Q f R` handles zero
  arguments: calls pass `#()`, and `R` is a predicate on the outcome.
- For a closure that never throws (never relates to `.inr`), `fnAtTS1 P Q f R` takes `R` on returns
  alone, and `wp_fnAtTS1` guarantees the call returns.
- A zero-parameter value whose type is listed in `turn` holds `fnAtW0`, with `wp_fnAtW0` and
  `fnAtW0_intro`.
- `fnAt1` holds no cells, so it is persistent.

`P` and `Q` are the same element predicates arrays use, so function values take and return frozen
objects and cannot write their arguments. Array arguments and results are frozen too
(`arrayElem P`). A `void` result is `#()`, described by `voidElem` with model `()`. Because
JavaScript returns `undefined`, `tsleanc` rejects passing `void` as a type argument. An optional
parameter (such as `label?: string`) has type `T | undefined`, and omitting it passes `undefined`
(model `none`). An arrow function may omit trailing parameters of its type (such as
`(before, after) => …` for a three-parameter type): it lowers with an unused parameter for each
omitted one and keeps its type's fact.

- **Triples.** A function parameter `h` is a `Val` with model `h₀`, and the precondition holds
  `fnAt1 P Q h h₀`. A function result is `fnAt1 P Q ret₁ retM₁`. A field holds its `fnAt` fact, or
  wraps it in `nullable` if optional.
- **Arrow functions.** `fnAt1_intro F` proves that a closure meets a relation. Its premise is a
  triple for one call that may use `F` (the persistent facts the closure needs, or `True`). A
  closure that reads an object argument whenever it runs needs that object frozen, so its spec is at
  `.frozen`.
- **A function used as a value**, such as `increment` in `{ increment: increment }`, counts as
  reached, and its user's proof takes its spec. Its Triple file defines `F.fnAt`, which proves
  `fnAt` from `F`'s `.frozen` triple and a `requires` that holds for every argument:
  `increment.fnAt (wp_increment .frozen) (fun _ => trivial)`. The relation is `F`'s `ensures`.
- **Calls.** `wp_fnAt1` calls a one-argument function value, and `wp_fnAt0` calls one with no
  parameters. Passing an object parameter requires freezing it first, and passing an array requires
  `arrayElem_intro`, which freezes it. Specify the result's predicate explicitly (as in
  `wp_fnAt0 (Q := intElem)`) when an intro pattern unpacks it before a side goal fixes it.
- **Comparing functions.** `h === F` and `h !== F` compare a function value against a function
  declaration `F` in the unit. `wp_pures` then leaves `decide (h = N.F)`, which it reduces when `h`
  is `N.F` or an arrow function; when `h` is a parameter, split on `h = N.F`. Because the comparison
  uses `F` as a value, the proof still takes `F`'s spec even when unused—name that hypothesis
  `_wp_F`.

A function declaration at the top of a function body is a local function. Because JavaScript creates
it when the body starts, the body first allocates a ref for each local function—and for each local
used by a closure created before that local's declaration—and stores the local functions' closures.
Each declaration then stores into its local's ref, and reads load from it. Allocate these refs with
`wp_alloc` and store into them as usual. `tsleanc` rejects a closure using a local if code that
could invoke the closure runs between creating the closure and declaring the local, because
JavaScript would throw there. `let x: T;` holds `undefined` until assigned. `f?.(a)` lowers to
`if (if f = null then true else f = undefined) then undefined else f a`.

To compare a function value with `undefined` when its model is `some R`:

```lean
isimp only [nullable_some] at Hfunction
ihave %hClosure := fnAt1_isClosure $$ Hfunction
wp_pures
simp only [hClosure.ne_lit, decide_false]
wp_pures
```

## Async functions

`async` functions, `await`, `p.then(f)`, `p.then(f, g)`, and `Promise.all([p, q])` lower to jobs
that run as in JavaScript: one at a time, in queued order. One lock, the turn, controls which code
may run and holds the job queue. Once a promise settles, it stores its outcome (a value or a
rejection reason) and its reactions. The rules are in `InductiveLean/TypeScript/Turn.lean`.

- **Order.** An async call runs the callee's body before the caller's next statement, up to its
  first `await` or completion. `await e` registers the rest of the body as a reaction on `e` and
  ends the job. Settling a promise (fulfilling or rejecting it) queues its reactions in registration
  order, and the queue drains before the next task starts. `return p` for a promise `p` takes two
  more jobs than `return v`. Which task runs next and when an external's promise settles are
  unspecified. No other job runs between two `await`s.
- **Rejections.** Awaiting a rejected promise outside a `try` ends the body and rejects the async
  function's promise with the same reason. `p.then(f)` rejects its promise when `p` rejects;
  `p.then(f, g)` calls `g` and fulfills its promise with `g`'s result. `Promise.all` is rejected by
  the first of its promises to reject. A reaction on a rejected promise receives the turn and `I`,
  with nothing known about the reason; `pending γ I p Q` therefore gives `Q v` only to code after an
  `await` or inside `f`, which runs only if `p` fulfills with `v`. `g` must take either no
  parameters or one parameter of type `unknown`.
- **Triples.** Any function that starts or awaits tasks (or calls one that does) takes the turn
  lock. Its triple takes the shared state `I` first (`F.triple I …`), requires
  `isLock γ turn I ∗ locked γ ∗ I`, and returns `locked γ ∗ I`. The spec stub writes
  `∀ I, F.triple (GF := GF) I …`.
- **Promises.** An async function—or an external returning a promise—returns `prom` with
  `pending γ I prom (fun v' => iprop(∃ …, ⌜v' = …⌝ ∗ … ∗ ⌜ensures …⌝))`. `F.Post` describes the
  promise's value just like a function returning `T`. The task holds any written object arguments
  until the promise resolves. `pending` represents the right to register the next reaction: `await`
  consumes it, while `wp_thenTR` returns it. An external takes no turn lock—even an async function
  with a body listed in `external`—but its triple still takes `I` and holds `isLock γ turn I`
  because its promise belongs to the turn. It fulfills or rejects the promise in its own task.
- **Shared state.** A task releases `I` at each `await`, so facts about `I` do not carry across. Put
  state written by multiple tasks in `I`; the code starting the program chooses `I` when creating
  the lock with `newTurn`. A spec reading shared state chooses its own `I` instead of quantifying
  `∀ I`.
- **Before the first `await`.** To state what the caller holds right after an async call (such as an
  object modified before the first `await`), write the spec as a custom triple placing that resource
  next to `pending` in the postcondition. In the body's proof, supply that resource as `wp_asyncT`'s
  `R`.
- **Function values.** A function value that starts or awaits tasks must have a type listed in
  `turn`, unless it is a `.then` callback (see below).
- **Not covered.** Promises cannot be parameters, fields, or array elements. Neither a promise's
  value nor a `.then` callback's result may have a `then` method, and a `.then` callback cannot
  return a promise.

An async function's proof:

```lean
intro shared turnName turn ledger
iintro %post ⟨#Hlock, Hlocked, Hshared, -⟩ Hpost
wp_rec
wp_pures
wp_apply (wp_asyncT turnName turn _ shared iprop(True)
  (fun value => iprop(∃ (result : Int), ⌜value = il_val(#(.int result))⌝ ∗
    ⌜F.ensures ⟨⟨ledger⟩, result⟩⌝)))
  $$ Hlock Hlocked Hshared []
· iintro %task Hlocked Hshared HowesTurn
  wp_pures
  wp_apply (h_readBalance shared turnName turn ledger) $$ [] with %readPromise HreadPending
  · iframe Hlock
  wp_pures
  wp_apply (wp_awaitT turnName turn task readPromise shared)
    $$ [Hlocked Hshared HowesTurn HreadPending]
  · iframe Hlock Hlocked Hshared HreadPending
    iapply canYield_of_owesTurn $$ HowesTurn
  iintro %value ⟨Hlocked, Hshared, HcanYield, %result, %rfl, %hResult⟩
  …
iintro %promise Hlocked Hshared - Hpending
iapply Hpost
iframe
```

`owesTurn turnName shared R task` states that the task still owes `R` to its caller.
`canYield_intro` turns `owesTurn turnName shared R task ∗ R` into `canYield turnName shared task`
(which `wp_awaitT` takes and returns), and `canYield_of_owesTurn` handles the `R := True` case.
Introduce an `await`'s result after the premise goal (as above) or pass its `Q` to `wp_awaitT` so
Lean resolves `Q` first. `wp_thenT` takes the callback's proof as a wand. `wp_thenT2` takes `f`'s
and `g`'s proofs as `A ∧ B` because only one runs, letting both use the caller's resources.
`wp_allT` takes `pendingAll turnName shared ps Qs` and returns a cell holding the values with
`resolvedAll Qs vs`. `return p` awaits a promise from `wp_resolvedT`, then awaits `p`.

To reason about job order, `wp_thenTR` passes a resource from one reaction on a promise to the next,
matching registration order. `wp_acquire` yields `drained turnName` (an empty queue with no job
running), and `wp_peek` then reads a fulfilled promise's value along with whatever its last reaction
left.

### Function values that start tasks

`turn = ["N.T"]` lists function types whose values may start or await tasks, or read and write
shared task state (such as a command runtime's `run` and its `complete` callback). Name a type alias
by its alias (such as `src.app.Finish`), and name an unaliased function type by where it appears
(such as `src.app.Runtime.run` for field `run` of `Runtime`). The unit declaring a type owns its
setting, and units using a library inherit the library's list.

- A value of a listed type holds `fnAtW1 iprop(locked γ ∗ I) P Q f R` (or `fnAtW2`, `fnAtW3`): calls
  borrow and return the turn and shared state. Call it with `wp_fnAtW1`, prove it for a closure with
  `fnAtW1_intro`, or lift a plain `fnAt1` fact with `fnAt1_fnAtW1`.
- A named type whose fields contain a listed value takes the frame before the permission:
  `Runtime.own F p v m`, with `F := iprop(locked γ ∗ I)` in a triple.
- Any function that calls a value of a listed type—or holds one in its parameters or result—takes
  the turn lock, so its triple holds `isLock γ turn I ∗ locked γ ∗ I`.
- An external whose signature holds a listed value takes the turn lock just like a function with a
  body, allowing its spec to call the value.
- An arrow function that starts or awaits tasks with an unlisted type raises an error naming the
  type, unless it is the value of a `const` inside a function body. No triple states a fact for such
  a local closure; the enclosing proof steps into each call. Wherever code passes, stores, or
  returns that local, the destination type must be listed if the closure starts or awaits tasks. A
  value that only touches shared state does not error, but no proof can verify it because plain
  `fnAt` lends no state. A wrong list can never produce an unsound proof.
- A listed value cannot be an array method callback, and cannot appear in a recursive type or module
  constant.

In a closure's proof, the frame arrives alongside the arguments:

```lean
iapply (fnAtW2_intro (isLock turnName turn shared))
· intro amountValue amount finishValue finishModel
  iintro %callPost ⟨#Hlock, ⟨Hlocked, Hshared⟩, %rfl, #Hfinish⟩ HcallPost
  …
```

## Throws

`throw e` exits the function with a thrown value, and calling a throwing function does the same
until a `try` catches it. A function that can throw returns `injl v` for a normal return of `v` and
`injr e` for a throw of `e`. A function can throw if it contains an uncaught `throw` or calls a
function that can throw. Functions that cannot throw keep their normal spec. Async functions never
throw to their caller: a throw rejects their promise, so their spec covers only the fulfilled case.

A throwing function adds a third condition after `ensures`:
`F.triple … F.requires F.ensures F.throws`. `F.ensures` holds on return, and `F.throws` holds on
throw. `F.Thrown` contains `old`, the post-call model of each written object argument (throws do
not undo writes), and `thrown : Val`. Split the cases cleanly between `ensures` and `throws`—for
example, positive amounts in `ensures` and non-positive amounts in `throws`. A stub's `throws`
defaults to `True`, allowing a throw whenever `requires` holds. Thrown values are opaque: the spec
holds none of their fields, so it cannot assert anything about an error message.

```lean
@[simp] abbrev requirePositive.ensures (s : requirePositive.Post) : Prop :=
  0 < s.old.amount ∧ s.ret = s.old.amount

@[simp] abbrev requirePositive.throws (s : requirePositive.Thrown) : Prop :=
  s.old.amount ≤ 0
```

An external can throw when listed in `throws` in the emit options, or when it is the standard
library's `JSON.parse` or one of its URI functions. Its spec uses the same `throws` condition to
state when it throws (such as `¬valid s.old.text`). Nothing proves this condition, so it is an
assumption.

A caller's proof matches the result as a disjunction:

```lean
wp_apply (wp_requirePositive amount) $$ [] with %requirePositiveOutcome
  (⟨%returned, %rfl, %hReturned⟩ | ⟨%thrown, %rfl, %hThrown⟩)
```

In the first branch, the proof continues with the returned value. In the second, `wp_pures` exits
the function and the proof establishes its own `throws` postcondition with `iright` and
`iexists thrown`. In an async function, a throw exits the body with
`wp_throwOutT_throw turnName turn task thrown shared` (taking `isLock turnName turn shared`,
`locked turnName`, `shared`, and `canYield turnName shared task`), while a return uses
`wp_throwOutT_return`. A `.then` handler can throw, which rejects the promise returned by `then`;
prove it with `wp_thenTE` or `wp_thenT2E`, whose handlers end with `thenResult`.

`try { A } catch (e) { B }` lowers to `tryCatch`, and `try { A } finally { F }` lowers to
`tryFinally`. Any function containing a `try` returns `injl v` from every `return`, wrapped in
`exceptionDoTagged` (or `exceptionDoThrows` if it can throw). Prove a `try` by applying the rule to
the combinator and then proving the body, ending with an outcome:

```lean
wp_bind (&tryCatch _)
iapply wp_tryCatch
wp_pures
wp_apply (h_readCount text) $$ [] with %readCountOutcome
  (⟨%returned, %rfl, %hReturned⟩ | ⟨%thrown, %rfl, %hThrown⟩)
· itrivial
· wp_pures
  iapply wp_catch_post_return   -- the body returned: `wp_catch_post_execute`, `_break`, `_continue`
  iapply wp_exceptionDoTagged_return
  …
· wp_pures
  iapply wp_catch_post_throw    -- the body threw: the handler runs on `e`
  imodintro
  wp_pures
  …
```

`wp_tryFinally` works the same way for `finally`: the body's proof ends with the `finally` block's
proof, which finishes with either `wp_finally_post_execute` (keeping the body's outcome) or
`wp_finally_post_return`, `_break`, or `_continue` (replacing it). An `await` guarded by a `try`
uses `wp_awaitTE`, yielding either `injl v` with `Q v` or `injr e`, alongside
`canYield turnName shared task` in both cases.

## Generics

A type parameter `S` maps to a model type `σ` and a value predicate `S : Val → σ → IProp GF`, which
describes values of type `S` just as an element predicate describes array elements.

- **Types.** A generic type's predicate takes its value predicates before the permission, as in
  `Node.own S p v m`. Instantiating it supplies the element predicates for its type arguments:
  `Node<Counter>` uses `Node.own (Counter.own .frozen) p v m`, and `Node<number>` uses
  `Node.own intElem p v m`.
- **Named union members.** `ButtonNode.own S p v m` expands to
  `Node.own S p v m ∗ ⌜Node.Model.kind m = "button"⌝`. Literals use `Node.button.wp_alloc` and
  `Node.button.toPermCells`, and proofs establish the discriminant fact with `rfl`. To treat a
  `ButtonNode` as a `Node`, unfold `ButtonNode.own` and drop the fact.
- **Members without type parameters.** `TextNode` in `Node<S>` has model `Node.Model σ`. Any
  function whose signature mentions it takes the union's type parameters after its own, as if it
  were generic. Callers instantiate them explicitly:
  `wp_text Counter.Model (Counter.own .frozen) .frozen`.
- **Triples.** `F.Pre σ` and `F.Post σ` take the model types. `F.triple σ S p requires ensures`
  takes the model types and value predicates before `p`.
- **Specs.** Specs quantify over every model type and every persistent predicate, so values of type
  `S` must be frozen or cell-free:

  ```lean
  abbrev button.spec : Prop :=
    ∀ (σ : Type) (S : Val → σ → IProp GF) [∀ v m, Persistent (S v m)] p,
      button.triple (GF := GF) σ S p button.requires button.ensures
  ```

- **Calls.** Apply a generic function's spec to the call's model types and predicates, such as
  `wp_button Counter.Model (Counter.own .frozen) permission`. Inside a generic function, forward the
  caller's `σ` and `S`.
- **Function values.** A generic function used as a value gets its function type from context. Its
  `F.fnAt` takes `σ` and `S` implicitly: `keep.fnAt (wp_keep σ S) (fun _ => trivial)`.

## Recursive types and unions of members

A named object type or union can reference itself inside an array field, such as
`children: Node<S>[]`; its model recurses through `List`. `Node.own` holds a container's children
with `Node.ownList`, and `Node.container.own_eq` rewrites a container's `Node.own` in terms of
`arrayAt` so array rules apply. A recursive object type `T` gets a single lemma, `T.own_eq`,
covering every model. Open a container with `isimp only [Node.container.own_eq] at Hnode`, and
rebuild it with `isimp only [Node.container.own_eq]` on the goal. Unfold other constructors with
`iunfold Node.own at Hnode`. Because children live in a frozen array, a function that returns one
has its spec at `.frozen`.

A named union whose members are all named members of a larger union—such as `ChildBearingNode<S>`
in `Node<S>`—shares the larger union's model. Its predicate combines the larger union's predicate
with the fact that the model uses one of its members' constructors. Drop that fact with
`ChildBearingNode.own_union`:
`ihave Hnode := ChildBearingNode.own_union S permission node _ $$ Hnode`. To narrow a `Node`, split
on the model's constructor, unfold `ChildBearingNode.own`, and prove the membership fact (such as
`Or.inl rfl`). A function accepting a `ChildBearingNode` receives that fact, closing non-member
cases with `simp [Node.Model.kind] at hKind`.

## Recursion

`tsleanc` splits reached functions into mutually recursive groups (counting functions used as values
or named as callbacks as called). A self-recursive function binds itself with `rec`. Mutually
recursive functions combine into a single value, `N.F.group` (named after the first function), which
takes a function tag followed by its arguments.

A recursive function `F` gets `F.tripleI : IProp GF` instead of `F.triple`. Its stub defines
`F.specI`, and `F.spec` asserts that it holds:

```lean
abbrev countButtons.specI (σ : Type) (S : Val → σ → IProp GF) : IProp GF :=
  iprop(∀ p, countButtons.tripleI σ S p countButtons.requires countButtons.ensures)

abbrev countButtons.spec : Prop :=
  ∀ (σ : Type) (S : Val → σ → IProp GF) [∀ v m, Persistent (S v m)],
    ⊢ countButtons.specI (GF := GF) σ S
```

Keep `∀ p` inside `F.specI` when the body calls `F` with a different permission (for example, a
node's children are frozen regardless of the node's own permission). Callers outside the group use
`F.spec` as usual, passing the permission first:
`wp_apply wp_countButtons σ S $$ %permission %node %nodeModel …`.

Each function in a group proves its `F.specI` from a later (`▷`) conjunction (`∧`) of every member's
`specI`:

```lean
theorem findFrom.wp_proof (wp_childAt : childAt.spec (GF := GF)) (σ : Type)
    (S : Val → σ → IProp GF) [∀ v m, Persistent (S v m)] :
    ▷ (find.specI (GF := GF) σ S ∧ findFrom.specI σ S) ⊢ findFrom.specI σ S := by
  iintro #Hrecursion %node %nodeModel %key %index !> %post ⟨#Hnode, %hIndexValid⟩ Hpost
  wp_rec
  wp_pures
  icases Hrecursion with ⟨#Hfind, #HfindFrom⟩
  …
  wp_apply Hfind $$ %_ %childModel %key [] with …
```

The first program step strips `▷`, allowing body calls to apply `Hrecursion` like a normal callee
spec. Because a loop body is a separate goal seeing only the loop invariant, include `Hrecursion` in
the invariant if the loop calls a group member. Callback proofs are separate goals too, so a
function mapping itself over an array uses `wp_arrayMap_frame` with `Hrecursion` as the frame. Specs
are usually Lean functions that mirror the code, defined by structural recursion on the node's model
and child list in a `mutual` block. Such a spec supports the proof. A card's proposition still
states the claim in its own terms ([Backing intent cards](common.md#backing-intent-cards)).

`tsleanc` rejects:

- a recursive function used as a value (a function named as a callback, such as `xs.map(f)`, is
  called rather than used as a value, so it may be recursive)
- an `opaque` function that calls itself, directly or indirectly
- a recursive call within a group passing type arguments other than the caller's own type
  parameters, in order
- mutually recursive functions with different numbers of type parameters

## Externals

For an external `E` (such as a function declared in a `.d.ts` file):

- `Code.lean` declares a class `N.Impls` with one field per external, and `def N.E [Impls] : Val`
  reads `E`'s field. A unit's class extends the classes of any libraries it uses, so an external
  called by two units shares one field. Definitions and theorems reaching an external take
  `[Impls]`, so app theorems hold for every implementation.
- Generation writes `Triple/<N>/Triples/Defs.lean` and a `Spec/<N>/E.lean` stub, with no proof file. Write
  `E`'s spec like any other function. Because `E`'s body is unknown, its triple holds every object
  argument exclusively unless the parameter is declared `Readonly<T>`. The triple file also defines
  `E.tripleAt f` (the same triple for any function `f`) so a proof can verify that a stand-in meets
  `E`'s spec.
- Proofs take each external's spec as a hypothesis `h_E`, and every theorem reaching `E` takes it
  too: `modules.main.rename.wp (h_normalized : modules.labels.normalized.spec)`.
- Generic externals take a model type and value predicate per type parameter, just like generic
  functions. Omitting an optional parameter passes `undefined`, written in the triple as
  `optionVal il_val(undefined) … none`. Rewrite the specialized spec with
  `simp only [optionVal_none] at hSpec` before `wp_apply hSpec`.
- A rest parameter of values (such as `console.error(...data: any[])`) packs trailing call arguments
  into a new array; apply `wp_arrayLit` with `P := valueElem fun value => value` before the call.
  Parameters of type `any` accept any value, like `unknown`.
- Method calls (including static methods on foreign globals/classes such as `Response.json`, or
  function-typed properties such as `undici-types`'s `readonly get: (name: string) => string | null`)
  and field reads on opaque types (such as `database.prepare(sql)` or `response.ok`) are calls of
  externals named after the declaring type and the member (`D1Database.prepare`, `Response.ok`, or
  `Response.json` without `self` for static calls). The receiver is the first argument (`self`),
  followed by the remaining arguments;
  the type's type parameters come before the method's. Overloaded methods get one external per
  overload, suffixed by position (`first_1`, `first_2`). Promise-returning methods use the same
  triple as any other promise-returning external. A `T | null` result (where `T` is a type
  parameter) is `nullable il_val(null) T ret retM`, with `T` chosen by the proof. Field reads always
  return the same object held by the field, so object and array results are frozen—write specs
  returning them at `.frozen`. `tsleanc` rejects writes to opaque fields and using opaque methods as
  values.
- When a declared type lies outside the subset (such as Hono's `env: E["Bindings"]` or
  `fetch`'s `RequestInfo | URL`), the external adopts the type resolved at its first call (for
  example, `fetch(url)` takes a string). Later calls with a different type are rejected. Type
  parameter constraints are ignored, so keep specs weak. A property with call signatures (such as
  Hono's `json`) becomes a method named after the property, with `_1`, `_2` for its signatures. An
  object literal passed to an opaque parameter (such as `fetch`'s `init`) passes as-is, with no
  proof holding its cells. Values of type `any` (such as `request.json()`) have type `unknown`.
- Non-opaque objects, arrays, and functions cannot become opaque values. Calling a value of an
  opaque function type (such as `send(url, init)` for `send: typeof fetch`) lowers to the external
  `fetch.call`, with the value as `self`.

Nothing proves an external's spec, so keep it as weak as proofs allow. An unsatisfiable spec—such
as one with `ensures` set to `False`—would make downstream theorems vacuous.

`external = ["N.F"]` treats the reached function or arrow-function module constant `N.F` as an
external even though it has a body (including type predicates `value is T`), or cuts off a reached
`ClassDeclaration` `N.C` at its constructor (`C.new`) and member signatures. Use it for code outside
the subset where proofs only need a spec (such as an HTTP call, a Zod guard, an `Error` subclass, a
wait, or display text), leaving the code in place. `tsleanc` checks only signatures: it neither
checks nor lowers the body, and does not reach declarations used only by `F`. Because nothing checks
the implementation against `F`'s spec, the spec is an assumption about that implementation. Unlike
`opaque`, a caller's proof can call `F`. If `F` already had a Proof file, delete it, because `F` no
longer has a proof.

`tsleanc` rejects:

- an `external` name that matches no reached function declaration with a body, arrow constant, or class
- a name listed in both `external` and `opaque`
- an external function or arrow constant named as an array callback
- a unit calling an external declared in a library it uses

An external parameter declared as `Readonly<T>` (such as `ledger: Readonly<Ledger>`) or
`Readonly<T>` combined with `undefined` or `null` (such as `Readonly<Ledger> | undefined`) counts
as read-only. The triple holds it with permission `p`, returns it with the same model, and omits it
from `E.Post`. Callers can therefore pass a frozen or nested object; without `Readonly`, `tsleanc`
rejects nested objects there. Because nothing checks that the external only reads it, `Readonly<T>`
on an external is an assumption just like the external's spec. One `p` covers both the argument and
any object result, so an external taking a frozen argument returns a frozen result, and its callers'
specs are at `.frozen` too. On a function with a body, `Readonly<T>` has no effect.

When code writes `(await response.json()) as T` or `read() as T` on a call declared to return `any`
or `Promise<any>`, `tsleanc` emits a separate external named after the asserted type (such as
`Response.json_as_Reply`). Its spec asserts a result of type `T`—an unproved assumption, like every
external spec—and any theorem reaching it notes the assumption in its doc comment. Each asserted
type gets its own external. `as` anywhere else is rejected.

### Externals named by an argument's type

An external's triple assigns one fixed type per parameter. Because `JSON.stringify`'s `value`
parameter has type `unknown` while typed objects have one cell per field, a single spec cannot
specify what text each object type produces (and no returning stand-in could meet such a spec).
`byArgument = ["JSON.stringify_1:value"]` takes `"E:P"` entries—the external's full name `E` and
declared parameter name `P`—and creates a separate external for each static argument type passed to
`P`. The split name appends the type, just like asserted results: `JSON.stringify_1_of_Snapshot`
for `Snapshot`, or `JSON.stringify_1_of_number` for a number.

- The suffix uses the argument's static type without literal types. An anonymous object literal is
  named from its call site—enclosing function, callee, and parameter—such as
  `JSON.stringify_1_of_bodyOf_stringify_value` for a literal in `bodyOf` (with `_2`, `_3` for later
  ones in the same place). Passing an unnamed type (such as a `Map`), omitting the argument, or
  naming a parameter the external lacks is an error.
- `E_of_T.triple` and `E_of_T.tripleAt f` take the argument at `T`'s model (`T.own p` before and
  after), letting specs describe type-specific output and stand-ins read the fields. The standard
  library's `JSON.stringify` only reads `value`, so its triple takes `value` with permission `p`.
  For other externals, the argument is treated as written unless declared `Readonly`. Apply the spec
  with the argument's model, as in
  `h_stringify_1_of_Snapshot permission snapshot snapshotModel none il_val(undefined) .undefined`.
- Each split external gets its own field in `Impls`, so a stand-in provides one function per type.
  Other settings target the split names: `realm = ["JSON"]` makes all of them realm calls, and
  `throws` names `JSON.stringify_1_of_Snapshot`. Only `byArgument` names `E`, and it rejects any
  name that matches no reached external. It also rejects standard library externals that throw (such
  as `JSON.parse`), because `tsleanc` recognizes their throwing behavior by name.
- Libraries and units each list their own `byArgument`. If a unit reaches `E_of_T` for a type a
  library also reaches, it reuses the library's field.

### Realm calls

Each realm (a tab, a worker, or the server) has its own global object—and therefore its own
`window`, `crypto`, and `history`. Because an external's spec sees only its arguments, it cannot
normally describe reading or modifying its realm's state. Listing `realm = ["crypto"]` makes every
reached external rooted at global `crypto` a realm call, while a full name like
`"src.app.fetchStep"` marks that single external. Because an opaque value's method is rooted at its
receiver value, only its full name can list it. `tsleanc` rejects any name matching no reached
external.

- A realm call passes the realm's global object as its first argument, before the receiver.
  `E.triple` and `E.tripleAt f` take `realm : Val` first (just as method triples take `self`), and
  `E.Pre` includes a `realm` field.
- Any function reaching a realm call (directly or through callees) takes `realm'` after the turn
  lock and before module-level `let` cells. Its triple, spec, and `Pre` take `realm : Val` first.
  Functions reaching no realm calls omit it. Pass the realm as the first argument when applying a
  callee's spec: `wp_apply h_randomUUID $$ %realm [] with …`.
- A function used as a value lowers to an arrow function closing over the realm. Its `F.fnAt` takes
  `realm : Val` and `hr : ∀ s, s.realm = realm → requires s` because `requires` may mention the
  realm. There is no `F.fnAtW`.
- Lowered code never creates the global object; the code starting the realm creates and passes it.
  Specs describe what it holds, such as an abstract predicate on the realm's global object. Module
  constants and module-level `let`s cannot reach realm calls.
- Libraries list their own `realm` entries too. A unit and library declaring the same external
  (sharing a field in `Impls`) must agree on whether it takes the realm.

## Opaque functions

`opaque = ["N.F"]` gives the reached function `N.F` a spec requiring `False` instead of a spec you
write and prove. Use it for code no proof ever executes, such as a route excluded by a guard. Do not
use it to work around a compiler rejection: `tsleanc` still checks and lowers `F`'s body, and
functions called by `F` are still reached. No Spec or Proof file is generated; `Triple/<N>/Triples/Defs.lean`
holds the spec, and `Link.lean` proves it without callee theorems. A caller's proof takes the spec
as a hypothesis and must prove `False` to call `F`, so proofs cover only paths that never invoke
`F`. Name the hypothesis `_wp_F` when unused.

`tsleanc` rejects an `opaque` name that matches no reached function with a body, an `opaque`
function used as a value, or one that calls itself.

## Placeholder proofs

A proof can remain `sorry` (the stub's body) until a result depends on it. Callers can still use
its spec, in which case the caller's theorem depends on `sorryAx`. Even a stub's conditions still
say something: the function never gets stuck on arguments of its types. A `sorry` inside a
function called only by an `opaque` function does not affect theorems of the opaque function's
callers.

## Module constants

A module constant is a top-level `const` in a file. `tsleanc` lowers any constant exported by a root
or read by a reached function or constant. A constant `C` lowers to a zero-parameter function, and
reading `C` becomes `&N.C #()`. It gets a Triple file, a Spec stub, and a Proof stub. Its `Pre` is
empty, `ret` holds its value, and its triple takes no permission because any objects and arrays it
contains are returned frozen. Its spec typically states the value's model:

```lean
@[simp] abbrev counterScope.ensures (s : counterScope.Post) : Prop :=
  s.ret =
    { read := fun page counter => counter = page.counter
      replace := fun page counter newPage => replaceCounter.ensures ⟨⟨page, counter⟩, newPage⟩ }
```

Its proof constructs the objects and freezes them with `T.toPermCells .frozen`. A function reading
`C` takes `wp_C` and calls it like a zero-argument function:
`wp_apply wp_counterScope $$ [] with %scope %scopeModel ⟨#Hscope, %hScope⟩`.

Because each read rebuilds the value (whereas JavaScript constructs it once), `tsleanc` rejects
writes to a constant and rejects `===` or `!==` when both operands may be objects or arrays held by
a reached constant. Comparing such a value with `null` or `undefined` is allowed.

`tsleanc` also rejects:

- a constant whose initializer calls a function, divides (`/`), takes `% 0`, or uses a spread
- a constant whose initializer references itself
- a constant without an initializer, such as `declare const`
- a constant with an anonymous object type, such as `const point = { x: 1 }` (give it an interface
  or type alias)

Constant-folded arithmetic/boolean/string expressions, `as const` array tuples, and enum members are
allowed in module constants. Enums (all-string or all-integer) lower as literal unions (`E.Member` /
`E["Member"]` inline to literals, and `switch` supports `string` and `number` discriminants with
literal or matching enum-member labels). Optional chaining supports `r?.[k]` (on arrays, records,
and `unknown`), nullable opaque field reads, and multi-hop chains (`a?.b.c`, `a?.b?.c`).

### Records

A constant can have type `Record<K, V>`, where `K` is `string` or a string-literal union. Its value
must be an object literal whose keys are identifiers or string literals other than `__proto__`. A
record lowers to an array of entries, so the constant's triple provides
`recordAt ret₁ Perm.frozen.dfrac P retM₁` (`arrayAt` with `entryElem P`). The rules live in
`InductiveLean/TypeScript/Record.lean`.

- **The constant's proof** constructs the entries with `wp_arrayLit` and `entryElem_intro`, then
  freezes the array with `arrayAt_toPerm .frozen`. Because the array is the value itself, begin that
  step with `iapply wp_fupd`.
- **`r[k]`** uses `wp_recordGet`, returning `nullable il_val(undefined) P v (ms.lookup k)` because
  JavaScript returns `undefined` for missing keys even though TypeScript types the read as `V`. A
  spec treating the result as `V` must prove `k` is present. When `K` is `string`, write
  `r[k] ?? d`. When `K` is a string-literal union, every valid `k` is present—prove it by cases on
  `U.valid`.
- **Inherited names.** Because `r["toString"]` returns a function in JavaScript when `r` lacks that
  key, `wp_recordGet` requires `(ms.lookup k).isSome ∨ k ∉ objectPrototypeKeys`. A function indexing
  `Record<string, V>` with an arbitrary string needs `s.k ∉ objectPrototypeKeys` in `requires`.

## Module-level lets

A top-level `let` is a shared binding across the module's functions, backed by one heap cell. Its
Lean definition `N.x` is a zero-parameter function that allocates the cell with its initial value
(or `undefined` for `let x;`). Like a module constant, it gets a Triple file, spec, and proof, and
module evaluation runs it once. Its initializer follows the rules for module constants, and an
uninitialized `let` has a type that includes `undefined`.

Any function that reads or writes the `let` (or calls one that does) takes the cell as an argument
before its declared parameters. The cell is a parameter of the function's triple, named after the
`let`: `(x : Loc) (x₀ : T.Model)`. `F.Pre` gets a field `x` holding the model, and `F.Post` gets
one when `F` writes the `let` (directly or through a callee). The triple holds
`cellAt x (DFrac.own 1) P x₀` when writing, and `cellAt x p.dfrac P x₀` otherwise. `P` follows the
same rules as object fields: objects and arrays stored in the cell are frozen, so functions
overwrite the cell rather than mutating its contents. The rules live in
`InductiveLean/TypeScript/Cell.lean`:

- `wp_cellNew` handles the `let`'s initialization, after `wp_rec` and `wp_pures`.
- `wp_cellLoad` handles reads; it returns a copy of the value, so it requires a persistent `P`.
- `wp_cellStore` handles assignments and takes the new value's predicate.
- When calling another function that uses the cell, pass the cell as its argument. A callee that
  only reads the cell takes it at permission `p`: pass `%.exclusive` (since `Perm.exclusive.dfrac`
  is `DFrac.own 1`), then simplify with `simp only [Perm.dfrac_exclusive]` where the fraction
  shows.

Although JavaScript throws a `ReferenceError` if a `let` is accessed before its declaration runs,
the subset has no module-level code that runs functions between the start of the module and a
declaration. Functions therefore run only after the declaration, and the cell in their triple exists
only from then on. A function
using a `let` cannot be recursive or used as a value, because function types have no slot for the
cell.

## Libraries

A library is a unit that other units use, so its specs and proofs live once, next to its code. Set
`library = true` on its `[[lean.emit]]` entry and place it before the units that use it. A library
names files in its first root's package by their package-relative path without a leading `src/`.
For example, in module `Core`, `inc` in `src/core.ts` becomes `Core.core.inc`, and its `opaque`
name is `core.inc`. Emission also writes `Library.toml` in its `out` directory with its settings:

```toml
module = "Core"
roots = [ "../../../src/core.ts" ]
tsconfig = "../../../tsconfig.json"
uses = []
opaque = [ "core.rare" ]
```

Once `Library.toml` exists in a selected Lake package, Specgen finds it and emits the library before
dependent units automatically. You can then remove the library's `[[lean.emit]]` entry; keeping it
simply emits the library twice.

A dependent unit lists each library it needs—including transitive libraries used by those
libraries—in `uses`. It can call the library's functions and use its types without re-lowering its
files. Proof stubs take library specs as hypotheses (such as `wp_inc : Core.core.inc.spec`), and
`Link.lean` passes the library's theorems. Object literals of a library type use the library's
`T.wp_alloc` and `T.toPermCells`. After changing a library's code, re-emit the library before
emitting dependent units; unit emission fails if the library's files differ from what its roots
produce.

`tsleanc` rejects:

- a function, constant, or type in a library's files that the library does not lower or declare
- a library function used as a value by a unit when the library does not use it as a value
- a unit file whose namespace starts with a library's module

## TypeScript proof patterns

`Code.lean` shows the lowered code that `wp_pures` steps through. `Types.lean` defines each type's
`T.own` and the arguments to `T.toPermCells`. `TypeLemmas.lean` holds lemmas about `T.own`, which
proofs import.

A numeric function with two branches:

```lean
theorem clamp.wp_proof : clamp.spec (GF := GF) := by
  intro number low high
  iintro %post %hRequires Hpost
  simp at hRequires
  wp_rec
  wp_pures
  by_cases hBelow : number < low
  · simp only [hBelow, decide_true]
    wp_pures
    imodintro
    iapply Hpost
    ipureintro
    simp
    omega
  simp only [hBelow, decide_false]
  wp_pures
  …
```

- **Reading and writing an object.** Unfold the predicate, then load and store. Pass the updated
  models to `iapply Hpost`, using `{ model with field := … }` rather than positional `⟨…⟩` when
  updating a multi-field `T.Model` so adding unrelated fields to `T` does not break the proof:

  ```lean
  intro «from» fromModel to toModel amount
  iintro %post ⟨Hfrom, Hto, %hRequires⟩ Hpost
  unfold Account.own
  simp only [Perm.dfrac_exclusive]
  icases Hfrom with ⟨%fromLocation, %rfl, HfromId, HfromBalance⟩
  icases Hto with ⟨%toLocation, %rfl, HtoId, HtoBalance⟩
  wp_rec
  wp_pures
  wp_load
  wp_pures
  wp_store
  wp_load
  wp_pures
  wp_store
  wp_pures
  imodintro
  iapply Hpost $$ %⟨fromModel.balance - amount⟩ %⟨toModel.balance + amount⟩
  dsimp only
  iframe
  ipureintro
  simp
  ```

- **Framed field contracts and replay checks.** When writing authored Lean contracts or stand-ins
  over objects in the heap, quantify over or frame uninspected `(location .ₗ "…")` cells rather
  than enumerating a closed field layout. For multi-step verification, prefer compositional
  `F.wp` proofs and `Machine` / `System` transitions over authored Lean replay plans (`*.Replay.Plan`)
  that hardcode `#returns_split`, `#reaches_split`, or `#reaches_steps_split` chunk/slice/step
  counts; compute any needed replay partitioning dynamically in tooling so unrelated code changes do
  not fail slice-count checks.

- **Building an object.** Allocate, store each field, then seal the object with its permission. To
  return a read-only parameter, unfold its predicate and frame its cells back together:

  ```lean
  wp_apply Tally.wp_alloc with %tallyObject ⟨HtallyObject, HlabelCell, HcountCell⟩
  · itrivial
  wp_pures
  wp_store
  wp_load
  wp_store
  wp_pures
  imod Tally.toPermCells permission $$ HtallyObject HlabelCell HcountCell with HnewTally
  imodintro
  iapply Hpost
  isplitl [Hid Hlabel Hcount]
  · iunfold Tally.own
    iexists tallyLocation
    iframe
    ipureintro
    rfl
  iframe
  ipureintro
  simpa using hNormalized
  ```

- **Building an object of the same type as a read parameter.** Open the parameter with
  `iunfold T.own at Hparameter`; a plain `unfold T.own` would also rewrite the result's `T.own` in
  the goal and `Hpost`, breaking later matches. When a field holds an object (with a frozen fact),
  use `iframe ∗ # %` to frame persistent and pure facts too. This example proves
  `function toggled(panel: Panel): Panel`, returning
  `{ item: panel.item, open: !panel.open, title: panel.title }`:

  ```lean
  intro permission panel panelModel
  iintro %post ⟨Hpanel, -⟩ Hpost
  iunfold Panel.own at Hpanel
  icases Hpanel with ⟨%panelLocation, %rfl, Hid, ⟨%itemValue, HitemField, #Hitem⟩, Hopen, Htitle⟩
  wp_rec
  wp_pures
  wp_apply Panel.wp_alloc with %panelObject ⟨HpanelObject, HitemCell, HopenCell, HtitleCell⟩
  · itrivial
  wp_pures
  wp_load
  wp_store
  wp_load
  wp_pures
  wp_store
  wp_load
  wp_store
  wp_pures
  imod Panel.toPermCells permission $$ HpanelObject HitemCell Hitem HopenCell HtitleCell
    with HnewPanel
  imodintro
  iapply Hpost
  isplitl [Hid HitemField Hopen Htitle]
  · iunfold Panel.own
    iexists panelLocation
    iframe ∗ # %
    ipureintro
    rfl
  iframe
  ipureintro
  simp
  ```

- **Frozen parts.** Copy a persistent fact with `#` (`ihave #HpageCopy := Hpage`), then unfold the
  copy with `iunfold Page.own at HpageCopy`.
- **Calls.** Apply the callee spec
  (`wp_apply wp_double $$ %elementModel [] with %doubled %hDoubled`), then prove `requires` with
  `· itrivial`. External hypotheses work the same way:
  `wp_apply h_normalized $$ %label [] with %text %hNormalized`.
- **`map`.** Prove the callback in a separate goal:

  ```lean
  wp_apply wp_arrayMap (Q := intElem) (g := (· * 2)) ?hf $$ Hnumbers
    with %resultLocation ⟨Hnumbers, Hresult⟩
  case hf =>
    intro element elementModel
    iintro %callPost %hElement HcallPost
    subst hElement
    wp_pures
    wp_apply wp_double $$ %elementModel [] with %doubled %hDoubled
    · itrivial
    simp only [double.ensures] at hDoubled
    subst hDoubled
    wp_pures
    iapply HcallPost
    ipureintro
    rfl
  wp_pures
  imod arrayAt_toPerm permission $$ Hresult with Hresult
  ```

- **`reduce`.** Supply the predicate and initial model for the accumulator:

  ```lean
  wp_apply wp_arrayReduce iprop(True)
    (fun accumulator (total : Int) => iprop(⌜accumulator = il_val(#(.int total))⌝))
    (fun total number _ => total + number) (P := intElem) (a₀ := 0) ?hf $$ [Hnumbers]
    with %result ⟨Hnumbers, %hResult⟩
  ```

- **`for…of`.** Apply `wp_arrayForOf` with an invariant over processed elements, a postcondition for
  `break`, and a postcondition for `return v`:

  ```lean
  wp_apply wp_arrayEmpty (P := intElem) with %copyLocation Hcopy
  · itrivial
  wp_pures
  wp_apply wp_arrayForOf
    (fun processed => iprop(arrayAt copyLocation (DFrac.own 1) intElem processed)) iprop(False)
    (fun _ => iprop(False)) ?body $$ Hnumbers Hcopy
    with %forOfOutcome ⟨Hnumbers, (⟨%hOutcome, (Hcopy | %⟨⟩)⟩ | ⟨%returned, -, %⟨⟩⟩)⟩
  case body =>
    intro processed elementModel remaining element _
    iintro %bodyPost ⟨Hcopy, %hElement⟩ HbodyPost
    subst hElement
    wp_pures
    wp_apply wp_arrayPush $$ [Hcopy] with Hcopy
    · iframe
      ipureintro
      rfl
    wp_pures
    iapply HbodyPost
    iapply wp_forOf_post_do $$ Hcopy
  subst hOutcome
  wp_pures
  ```

- **`while` and `for`.** `wp_for` takes four propositions: the loop invariant, what holds when the
  condition is true, what holds after a false condition or `break`, and what holds after `return v`.
  End the body with `wp_for_post_do`, `wp_for_post_continue`, `wp_for_post_break`, or
  `wp_for_post_return`:

  ```lean
  wp_alloc value with Hvalue
  wp_pures
  wp_apply wp_for _ _ _ iprop(value ↦ some il_val(#(.int 0))) iprop(value ↦ some il_val(#(.int 0)))
    iprop(value ↦ some il_val(#(.int 1))) (fun _ => iprop(False)) ?cond ?body $$ Hvalue
    with %loopOutcome (⟨%rfl, Hvalue⟩ | ⟨%returned, -, %⟨⟩⟩)
  case cond =>
    iintro %condPost Hvalue HcondPost
    wp_pures
    imodintro
    iapply HcondPost $$ %true
    simp only [↓reduceIte]
    iexact Hvalue
  case body =>
    iintro %bodyPost Hvalue HbodyPost
    wp_pures
    wp_store
    imodintro
    iapply HbodyPost
    iapply wp_for_post_break $$ Hvalue
  ```

- **`T | undefined` results.** Instantiate the model, then simplify the value:
  `ispecialize Hpost $$ %(some model)` followed by `simp only [optionVal_some]`, or `%none` followed
  by `optionVal_none`.
- **Unions and `switch`.** Run `cases` on the model after `wp_pures`, then `simp only [U.own]` or
  `iunfold U.own at Hunion`. A `switch` lowers to a chain of `if`s on `===`.
- **Function values.** Use `iapply fnAt1_intro iprop(True)` to prove a closure's relation, giving
  one goal for the call and one for the frame:

  ```lean
  iapply Hpost $$ %_ %(fun counter updated => updated = { counter with filter := filter })
  isplitl
  · iapply fnAt1_intro iprop(True)
    · intro counterValue counterModel
      iintro %callPost ⟨-, Hcounter⟩ HcallPost
      wp_rec
      wp_pures
      …
    · itrivial
  ipureintro
  rfl
  ```

## What a TypeScript proof covers

- Numbers are unbounded integers. They match JavaScript doubles only for integers whose results stay
  within ±2^53. `%` follows JavaScript's sign rule (`-7 % 2` is `-1`); in conditions `Int.tmod x 0`
  is `x`, whereas dividing by zero gets stuck in code.
- Strings are UTF-16 code units, matching JavaScript, so `"😀".length` is 2.
- `===` and `!==` compare objects and arrays by identity, as in JavaScript.
- Externals are trusted through their specs: every theorem reaching an external takes its spec as a
  hypothesis, so the theorem holds for any implementation meeting that spec.
- `opaque` functions are unproved. Theorems cover only executions that never call them.
- `Readonly<T>` on an external's parameter is trusted: nothing verifies that the external does not
  mutate that argument.
- Tasks model threads taking turns under one lock, with jobs running in JavaScript's order. Task
  scheduling order and when an external's promise settles are unspecified.
- `Triple/<N>/Triples/Defs.lean` is trusted to describe calls accurately: it determines which objects a call
  holds and which values the conditions see. The conditions themselves are Lean, so readers inspect
  the claim in the spec file.
- A `.frozen` spec covers only calls with frozen read-only arguments, while a `∀ p` spec covers both
  permissions. In general, a proof cannot show that two frozen objects are distinct.
- Reading a missing field on an object gets stuck (whereas JavaScript returns `undefined`), so no
  proof can cover such a read.
