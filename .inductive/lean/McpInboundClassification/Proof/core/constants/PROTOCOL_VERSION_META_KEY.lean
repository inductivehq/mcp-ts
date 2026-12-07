import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.core.constants.Triples.Defs
import McpInboundClassification.Spec.core.constants.PROTOCOL_VERSION_META_KEY

namespace McpInboundClassification.core.constants
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem PROTOCOL_VERSION_META_KEY.wp_proof :
    PROTOCOL_VERSION_META_KEY.spec (GF := GF) := by
  iintro %post _ Hpost
  wp_rec
  imodintro
  iapply Hpost
  ipureintro
  exact ⟨rfl, trivial⟩

end

end McpInboundClassification.core.constants
