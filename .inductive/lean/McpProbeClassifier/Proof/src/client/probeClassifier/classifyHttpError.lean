import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyHttpError
import McpProbeClassifier.Triple.«core-internal».errors.sdkErrors.SdkHttpError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».errors.sdkErrors.SdkHttpError.new
import McpProbeClassifier.Spec.src.client.probeClassifier.parseJsonRpcErrorBody
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyRpcError

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyHttpError.wp_proof
    (h_new : «core-internal».errors.sdkErrors.SdkHttpError.new.spec (GF := GF))
    (wp_parseJsonRpcErrorBody : parseJsonRpcErrorBody.spec (GF := GF))
    (wp_classifyRpcError : classifyRpcError.spec (GF := GF)) :
    classifyHttpError.spec (GF := GF) := by
  sorry

end

end McpProbeClassifier.src.client.probeClassifier
