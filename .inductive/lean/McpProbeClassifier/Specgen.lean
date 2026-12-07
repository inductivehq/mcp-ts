import McpProbeClassifier.Spec.Intent.Boundaries
import McpProbeClassifier.Spec.Intent.Predicates
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

/-! Specgen intent backing

[[backing]]
cardIds = ["01a24d84-0c02-70fd-a9b8-a3e9e2676a79"] # probe-classifier-auth-5xx-and-corrective-safety
theorem = "McpProbeClassifier.«a probe verdict is an error for auth, 5xx and network failures, modern for a shared version, and corrective only for a mutual modern version»"
module = "McpProbeClassifier.Proof.Guarantees.ProbeClassifierAuthFiveHundredAndCorrectiveSafety"
explanation = "Auth-required, HTTP 401 or 403, HTTP 5xx, unusable-reply, HTTP-transport timeout or closed, and Node network-error outcomes give an error verdict, never legacy. A reply that the modern codec accepts as a DiscoverResult gives a modern verdict with the first client-preferred version the server also supports. For a -32022 error that lists supported versions, the verdict is corrective with the first client-preferred modern version the server supports, and an error when the server lists a modern version but the client shares none. Assumes DiscoverContract (codecForVersion, WireCodec.validateResult, JSON.parse returning modeled JSON without foreign values or arrays on JSON-RPC error objects, Error/TypeError runtime behavior on plain Error instances and non-nullish instanceof targets, and SdkError/SdkHttpError/UnsupportedProtocolVersionError/String calls returning) and OutcomeCarriedValuesUsable on the outcome."
proposition = "McpProbeClassifier.Specgen.«a probe verdict is an error for auth, 5xx and network failures, modern for a shared version, and corrective only for a mutual modern version»"
files = [{ path = ".inductive/lean/McpProbeClassifier/Proof/Guarantees/ProbeClassifierAuthFiveHundredAndCorrectiveSafety.lean", purpose = "Prove the claim from the generated code's specs." }]
-/

def McpProbeClassifier.Specgen.«a probe verdict is an error for auth, 5xx and network failures, modern for a shared version, and corrective only for a mutual modern version» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpProbeClassifier.Impls]
    (discoverBoundary : McpProbeClassifier.Intent.DiscoverBoundary),
    McpProbeClassifier.Intent.DiscoverContract (GF := GF) discoverBoundary →
    ∀ (permission : InductiveLean.TypeScript.Perm),
      McpProbeClassifier.src.client.probeClassifier.classifyProbeOutcome.triple (GF := GF) permission
        (fun preState => McpProbeClassifier.Intent.OutcomeCarriedValuesUsable preState.outcome)
        (fun postState => McpProbeClassifier.Intent.probeVerdictRules discoverBoundary postState.old.outcome postState.old.context postState.ret)
        (fun _ => False)
)
