import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.«core-internal».wire.codec.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».wire.codec.MODERN_WIRE_REVISION

namespace McpProbeClassifier.«core-internal».wire.codec
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem MODERN_WIRE_REVISION.wp_proof :
    MODERN_WIRE_REVISION.spec (GF := GF) := by
  iintro %post _ Hpost
  wp_rec
  imodintro
  iapply Hpost
  ipureintro
  exact ⟨rfl, trivial⟩

end

end McpProbeClassifier.«core-internal».wire.codec
