import InductiveLean.Web
import McpProbeClassifier.Triple.Error.Triples.Defs
import McpProbeClassifier.Triple.JSON.Triples.Defs
import McpProbeClassifier.Triple.String.Triples.Defs
import McpProbeClassifier.Triple.TypeError.Triples.Defs
import McpProbeClassifier.Triple.«core-internal».errors.sdkErrors.SdkError.Triples.Defs
import McpProbeClassifier.Triple.«core-internal».errors.sdkErrors.SdkHttpError.Triples.Defs
import McpProbeClassifier.Triple.«core-internal».types.errors.UnsupportedProtocolVersionError.Triples.Defs
import McpProbeClassifier.Triple.«core-internal».wire.codec.Triples.Defs
import McpProbeClassifier.Triple.«core-internal».wire.codec.WireCodec.Triples.Defs
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.Intent
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

mutual
/-- True when `unknownValue` does not contain the `foreign` constructor anywhere inside it. -/
def UnknownNoForeign : Unknown → Prop
  | .foreign _ => False
  | .array elements => UnknownNoForeignList elements
  | .object entries => UnknownNoForeignEntries entries
  | _ => True

/-- True when every element in an `Unknown` array list satisfies `UnknownNoForeign`. -/
def UnknownNoForeignList : List Unknown → Prop
  | [] => True
  | head :: tail => UnknownNoForeign head ∧ UnknownNoForeignList tail

/-- True when every value in an `Unknown` object entry list satisfies `UnknownNoForeign`. -/
def UnknownNoForeignEntries : List (List UInt16 × Unknown) → Prop
  | [] => True
  | (_, head) :: tail => UnknownNoForeign head ∧ UnknownNoForeignEntries tail
end

/-- Parsed JSON is free of `foreign` values and is not an array at the root, `.error`, or
`.error.data` positions checked by JSON-RPC error parsing. -/
def JsonRpcParsedSafe (parsed : Unknown) : Prop :=
  UnknownNoForeign parsed ∧
  parsed.isArray = false ∧
  (parsed.get (utf16 "error")).isArray = false ∧
  ((parsed.get (utf16 "error")).get (utf16 "data")).isArray = false

/-- The trusted wire codec and runtime error/JSON boundary: which values are the modern codec,
which raw replies it accepts as a `DiscoverResult`, and which values are plain `Error` instances
constructed by `new Error`. -/
structure DiscoverBoundary where
  isModernCodec : Val → Prop
  discoverResult : Unknown → Option «core-internal».types.types.DiscoverResult.Model
  isPlainError : Val → Prop

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF] [Impls]

/-- Trusted codec and runtime boundary: `codecForVersion` of the modern wire revision gives a
non-nullish modern codec; `WireCodec.validateResult` accepts a raw reply exactly when
`discoverBoundary` gives it a `DiscoverResult`; `JSON.parse` returns modeled JSON-RPC error values;
`Error.instanceof` returns `true` only on non-nullish values; `new Error` produces a plain `Error`
location (not `TypeError`, with `.name` equal to `"Error"`); and the remaining `Error`, `TypeError`,
`String`, `SdkError`, `SdkHttpError`, and `UnsupportedProtocolVersionError` externals return. -/
def DiscoverContract (discoverBoundary : DiscoverBoundary) : Prop :=
  McpProbeClassifier.«core-internal».wire.codec.codecForVersion.triple (GF := GF)
    (fun preState => preState.version = some (utf16 "2026-07-28"))
    (fun postState =>
      discoverBoundary.isModernCodec postState.ret ∧
      postState.ret ≠ il_val(null) ∧
      postState.ret ≠ il_val(undefined)) ∧
  (∀ (modelType : Type) (methodPred : Val → modelType → IProp GF)
      [∀ value model, Persistent (methodPred value model)] (permission : Perm),
    McpProbeClassifier.«core-internal».wire.codec.WireCodec.validateResult_1.triple (GF := GF)
      modelType methodPred permission
      (fun preState => discoverBoundary.isModernCodec preState.self)
      (fun postState =>
        (∀ discover, discoverBoundary.discoverResult postState.old.raw = some discover →
          postState.ret = .true discover) ∧
        (discoverBoundary.discoverResult postState.old.raw = none →
          ∀ value, postState.ret ≠ .true value))) ∧
  McpProbeClassifier.JSON.parse.triple (GF := GF) (fun _ => True)
    (fun postState => JsonRpcParsedSafe postState.ret) (fun _ => True) ∧
  McpProbeClassifier.Error.new.triple (GF := GF) (fun _ => True)
    (fun postState =>
      (∃ cell, postState.ret = il_val(#(.loc cell))) ∧
      discoverBoundary.isPlainError postState.ret) ∧
  McpProbeClassifier.TypeError.instanceof.triple (GF := GF) (fun _ => True)
    (fun postState =>
      ∀ inner, postState.old.value = .foreign inner →
        discoverBoundary.isPlainError inner → postState.ret = false) ∧
  McpProbeClassifier.Error.instanceof.triple (GF := GF) (fun _ => True)
    (fun postState =>
      postState.ret = true →
      postState.old.value ≠ .null ∧ postState.old.value ≠ .undefined) ∧
  McpProbeClassifier.Error.name.triple (GF := GF) (fun _ => True)
    (fun postState =>
      discoverBoundary.isPlainError postState.old.self → postState.ret = utf16 "Error") ∧
  McpProbeClassifier.Error.message.triple (GF := GF) (fun _ => True) (fun _ => True) ∧
  McpProbeClassifier.String.fromUnknown.triple (GF := GF) (fun _ => True) (fun _ => True) ∧
  McpProbeClassifier.«core-internal».errors.sdkErrors.SdkError.new.triple (GF := GF)
    (fun _ => True) (fun _ => True) ∧
  McpProbeClassifier.«core-internal».errors.sdkErrors.SdkHttpError.new.triple (GF := GF)
    (fun _ => True) (fun _ => True) ∧
  McpProbeClassifier.«core-internal».types.errors.UnsupportedProtocolVersionError.new.triple (GF := GF)
    (fun _ => True) (fun _ => True)

end

end McpProbeClassifier.Intent
