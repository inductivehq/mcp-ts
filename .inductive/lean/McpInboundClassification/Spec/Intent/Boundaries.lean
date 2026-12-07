import McpInboundClassification.Triple.String.Triples.Defs
import McpInboundClassification.Triple.src.shared.mcpParamHeaders.Triples.Defs
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Triple.src.types.errors.UnsupportedProtocolVersionError.Triples.Defs
import McpInboundClassification.Triple.src.types.guards.Triples.Defs
import McpInboundClassification.Triple.src.wire.codec.Triples.Defs
import McpInboundClassification.Triple.src.wire.codec.WireCodec.Triples.Defs
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import InductiveLean.Web

namespace McpInboundClassification.Intent
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript InductiveLean.Web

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

/-- `value` has the JSON-RPC request shape enforced by `isJSONRPCRequest`. -/
def IsJsonRpcRequestShape (value : Unknown) : Prop :=
  ∃ entries, value = .object entries ∧
    (∃ val, entries.lookup (utf16 "method") = some val ∧ ∃ s, val = .string s) ∧
    (∃ val, entries.lookup (utf16 "jsonrpc") = some val ∧ ∃ s, val = .string s ∧ s = utf16 "2.0") ∧
    (∃ val, entries.lookup (utf16 "id") = some val ∧ ((∃ s, val = .string s) ∨ (∃ n, val = .number n)))

/-- `value` has the JSON-RPC notification shape enforced by `isJSONRPCNotification`. -/
def IsJsonRpcNotificationShape (value : Unknown) : Prop :=
  ∃ entries, value = .object entries ∧
    (∃ val, entries.lookup (utf16 "method") = some val ∧ ∃ s, val = .string s) ∧
    (∃ val, entries.lookup (utf16 "jsonrpc") = some val ∧ ∃ s, val = .string s ∧ s = utf16 "2.0")

/-- The trusted runtime pieces that inbound classification relies on, abstractly: ASCII case
conversion, the JSON-RPC shape guards, the modern wire codec's envelope validation, the decoding of
parameter header values, and the code, message and data of protocol errors. -/
structure InboundBoundary where
  stringCase : StringCaseBoundary
  isRequest : Unknown → Prop
  isNotification : Unknown → Prop
  isResultResponse : Unknown → Prop
  isErrorResponse : Unknown → Prop
  isModernCodec : Val → Prop
  envelopeIssues : Unknown → List McpInboundClassification.src.wire.codec.EnvelopeIssue.Model
  decodeParameter : List UInt16 → Option (List UInt16)
  errorCode : Val → Int
  errorMessage : Val → List UInt16
  errorData : Val → Unknown

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF] [Impls]

/-- Trusted boundary: each runtime piece behaves as `boundary` says. A guard answers `true` exactly
when `boundary` accepts the value, and `isRequest`/`isNotification` accept only valid JSON-RPC shapes.
`new ProtocolError` gives an error with the given code, message and data (for both `unknownAt` values
and `{ supported }` arrays), and `new UnsupportedProtocolVersionError` gives one with code -32022 and
data that lists the supported versions and the requested one. -/
def InboundContract (boundary : InboundBoundary) : Prop :=
  McpInboundClassification.String.toUpperCase.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = boundary.stringCase.toUpperCase post.old.self) ∧
  McpInboundClassification.src.types.guards.isJSONRPCRequest.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = true ↔ boundary.isRequest post.old.value) ∧
  (∀ value, boundary.isRequest value → IsJsonRpcRequestShape value) ∧
  McpInboundClassification.src.types.guards.isJSONRPCNotification.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = true ↔ boundary.isNotification post.old.value) ∧
  (∀ value, boundary.isNotification value → IsJsonRpcNotificationShape value) ∧
  McpInboundClassification.src.types.guards.isJSONRPCResultResponse.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = true ↔ boundary.isResultResponse post.old.value) ∧
  McpInboundClassification.src.types.guards.isJSONRPCErrorResponse.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = true ↔ boundary.isErrorResponse post.old.value) ∧
  McpInboundClassification.src.shared.mcpParamHeaders.decodeMcpParamValue.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = boundary.decodeParameter post.old.value) ∧
  McpInboundClassification.src.types.errors.ProtocolError.new.triple (GF := GF) (fun _ => True)
    (fun post => boundary.errorCode post.ret = post.old.code ∧ boundary.errorMessage post.ret = post.old.message ∧
      boundary.errorData post.ret = post.old.data ∧
      post.ret ≠ il_val(null) ∧ post.ret ≠ il_val(undefined)) ∧
  (∀ (supportedLoc supportedObjLoc : Loc) (supportedVersions : List (List UInt16))
      (code : Int) (message : List UInt16),
    {{ supportedObjLoc ↦ some il_val(#0) ∗
       (supportedObjLoc .ₗ "supported") ↦ some il_val(#(.loc supportedLoc)) ∗
       arrayAt (GF := GF) supportedLoc (DFrac.own 1) strElem supportedVersions }}
      il(&McpInboundClassification.src.types.errors.ProtocolError.new
        #(.int code) #(.str16 message) #(.loc supportedObjLoc))
    {{ (ret₁ : Val), RET ret₁;
       ⌜boundary.errorCode ret₁ = code ∧
        boundary.errorMessage ret₁ = message ∧
        ret₁ ≠ il_val(null) ∧ ret₁ ≠ il_val(undefined) ∧
        ∃ entries, boundary.errorData ret₁ = .object entries ∧
          entries.lookup (utf16 "supported") = some (.array (supportedVersions.map Unknown.string)) ∧
          entries.lookup (utf16 "requested") = none⌝ }}) ∧
  McpInboundClassification.src.types.errors.ProtocolError.code.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = boundary.errorCode post.old.self) ∧
  McpInboundClassification.src.types.errors.ProtocolError.message.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = boundary.errorMessage post.old.self) ∧
  McpInboundClassification.src.types.errors.ProtocolError.data.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = boundary.errorData post.old.self) ∧
  McpInboundClassification.src.types.errors.UnsupportedProtocolVersionError.new.triple (GF := GF) (fun _ => True)
    (fun post => boundary.errorCode post.ret = -32022 ∧
      post.ret ≠ il_val(null) ∧ post.ret ≠ il_val(undefined) ∧
      ∃ entries, boundary.errorData post.ret = .object entries ∧
        entries.lookup (utf16 "supported") = some (.array (post.old.data.supported.map Unknown.string)) ∧
        entries.lookup (utf16 "requested") = some (.string post.old.data.requested)) ∧
  McpInboundClassification.src.wire.codec.codecForVersion.triple (GF := GF)
    (fun pre => pre.version = some (utf16 "2026-07-28"))
    (fun post => boundary.isModernCodec post.ret ∧ post.ret ≠ il_val(null) ∧ post.ret ≠ il_val(undefined)) ∧
  ∀ (permission : Perm),
    McpInboundClassification.src.wire.codec.WireCodec.validateEnvelopeMeta.triple (GF := GF) permission
      (fun pre => boundary.isModernCodec pre.self)
      (fun post => post.ret = boundary.envelopeIssues post.old.«meta»)

end

end McpInboundClassification.Intent
