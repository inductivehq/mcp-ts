import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.UNSUPPORTED_PROTOCOL_VERSION

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem UNSUPPORTED_PROTOCOL_VERSION.wp_proof :
    UNSUPPORTED_PROTOCOL_VERSION.spec (GF := GF) := by
  iintro %post _ Hpost
  wp_rec
  imodintro
  iapply Hpost
  ipureintro
  exact ⟨rfl, trivial⟩

end

end McpProbeClassifier.src.client.probeClassifier
