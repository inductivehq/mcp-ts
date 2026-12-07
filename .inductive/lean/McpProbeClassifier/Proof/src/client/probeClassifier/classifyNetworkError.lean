import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyNetworkError
import McpProbeClassifier.Spec.src.client.probeClassifier.isOpaqueFetchTypeError
import McpProbeClassifier.Triple.«core-internal».errors.sdkErrors.SdkError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».errors.sdkErrors.SdkError.new
import McpProbeClassifier.Spec.src.client.probeClassifier.describeError

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyNetworkError.wp_proof
    (wp_isOpaqueFetchTypeError : isOpaqueFetchTypeError.spec (GF := GF))
    (h_new : «core-internal».errors.sdkErrors.SdkError.new.spec (GF := GF))
    (wp_describeError : describeError.spec (GF := GF)) :
    classifyNetworkError.spec (GF := GF) := by
  sorry

end

end McpProbeClassifier.src.client.probeClassifier
