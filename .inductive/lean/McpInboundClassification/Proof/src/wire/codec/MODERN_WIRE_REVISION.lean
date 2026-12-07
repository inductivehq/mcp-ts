import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.wire.codec.Triples.Defs
import McpInboundClassification.Spec.src.wire.codec.MODERN_WIRE_REVISION

namespace McpInboundClassification.src.wire.codec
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

end McpInboundClassification.src.wire.codec
