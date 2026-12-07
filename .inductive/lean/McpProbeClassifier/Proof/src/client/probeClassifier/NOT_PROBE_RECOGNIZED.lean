import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.NOT_PROBE_RECOGNIZED

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem NOT_PROBE_RECOGNIZED.wp_proof :
    NOT_PROBE_RECOGNIZED.spec (GF := GF) := by
  sorry

end

end McpProbeClassifier.src.client.probeClassifier
