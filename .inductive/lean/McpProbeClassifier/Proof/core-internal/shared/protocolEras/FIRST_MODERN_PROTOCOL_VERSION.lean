import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem FIRST_MODERN_PROTOCOL_VERSION.wp_proof :
    FIRST_MODERN_PROTOCOL_VERSION.spec (GF := GF) := by
  iintro %post _ Hpost
  wp_rec
  imodintro
  iapply Hpost
  ipureintro
  exact ⟨rfl, trivial⟩

end

end McpProbeClassifier.«core-internal».shared.protocolEras
