import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.parseJsonRpcErrorBody
import McpProbeClassifier.Triple.JSON.Triples.Defs
import McpProbeClassifier.Spec.JSON.parse

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem parseJsonRpcErrorBody.wp_proof (h_parse : JSON.parse.spec (GF := GF)) :
    parseJsonRpcErrorBody.spec (GF := GF) := by
  sorry

end

end McpProbeClassifier.src.client.probeClassifier
