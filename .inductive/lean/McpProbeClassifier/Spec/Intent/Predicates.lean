import McpProbeClassifier.Spec.Intent.Boundaries

namespace McpProbeClassifier.Intent
open InductiveLean InductiveLean.TypeScript

/-- A probe outcome, as the program models it. -/
abbrev ProbeOutcome := McpProbeClassifier.src.client.probeClassifier.ProbeOutcome.Model

/-- The context a probe runs in, as the program models it. -/
abbrev ProbeContext := McpProbeClassifier.src.client.probeClassifier.ProbeClassifierContext.Model

/-- A probe verdict, as the program models it. -/
abbrev ProbeVerdict := McpProbeClassifier.src.client.probeClassifier.ProbeVerdict.Model

/-- The unknown values a probe outcome carries are usable by the classifier: RPC error `data` has
no `foreign` values and is not an array, and network/unusable errors hold only foreign cells. -/
def OutcomeCarriedValuesUsable (outcome : ProbeOutcome) : Prop :=
  match outcome with
  | .«rpc-error» _ _ data => UnknownNoForeign data ∧ data.isArray = false
  | .«network-error» error => error.foreignCells
  | .«unusable-reply» error => error.foreignCells
  | _ => True

/-- The verdict is an error: it names no legacy fallback and no modern version. -/
def IsErrorVerdict (verdict : ProbeVerdict) : Prop := ∃ error, verdict = .error error

/-- A protocol version is modern when it does not sort before the first modern revision, 2026-07-28,
comparing UTF-16 code units. -/
def IsModernProtocolVersion (version : List UInt16) : Prop := ¬ version < utf16 "2026-07-28"

/-- `version` is the first of the `preferred` versions that satisfies `shared`. -/
def FirstShared (preferred : List (List UInt16)) (shared : List UInt16 → Prop) (version : List UInt16) : Prop :=
  ∃ skipped remaining, preferred = skipped ++ version :: remaining ∧ shared version ∧
    ∀ earlier ∈ skipped, ¬ shared earlier

/-- The error data of a version-negotiation error lists `supported` versions, and `supported` is not empty. -/
def ListsSupportedVersions (data : Unknown) (supported : List (List UInt16)) : Prop :=
  supported ≠ [] ∧ ∃ entries, data = .object entries ∧
    entries.lookup (utf16 "supported") = some (.array (supported.map Unknown.string))

/-- What a probe verdict must be for each outcome: no legacy fallback after an auth, HTTP 401 or 403,
HTTP 5xx, unusable-reply, or (over HTTP) timeout or closed outcome, or a network error in Node; the
first overlapping modern version for a valid `DiscoverResult`; and, for an unsupported-protocol-version
error (-32022), a corrective verdict when the client and server share a modern version and an error
verdict when the server lists modern versions but none is shared. -/
def probeVerdictRules (discoverBoundary : DiscoverBoundary) (outcome : ProbeOutcome) (context : ProbeContext)
    (verdict : ProbeVerdict) : Prop :=
  match outcome with
  | .«auth-required» _ => IsErrorVerdict verdict
  | .«unusable-reply» _ => IsErrorVerdict verdict
  | .«http-error» status _ _ => (status = 401 ∨ status = 403 ∨ 500 ≤ status) → IsErrorVerdict verdict
  | .closed => context.transportKind = utf16 "http" → IsErrorVerdict verdict
  | .timeout _ => context.transportKind = utf16 "http" → IsErrorVerdict verdict
  | .«network-error» _ => context.environment = utf16 "node" → IsErrorVerdict verdict
  | .result raw =>
    ∀ discover, discoverBoundary.discoverResult raw = some discover →
      ∀ version, FirstShared context.clientModernVersions (fun candidate => candidate ∈ discover.supportedVersions) version →
        verdict = .modern version discover
  | .«rpc-error» code _ data =>
    code = -32022 → ∀ supported, ListsSupportedVersions data supported →
      (∀ version, FirstShared context.clientModernVersions (fun candidate => candidate ∈ supported ∧ IsModernProtocolVersion candidate) version →
        ∃ error, verdict = .corrective version error) ∧
      ((∃ modernVersion, modernVersion ∈ supported ∧ IsModernProtocolVersion modernVersion) →
        (∀ version ∈ context.clientModernVersions, version ∈ supported → ¬ IsModernProtocolVersion version) →
        IsErrorVerdict verdict)

end McpProbeClassifier.Intent
