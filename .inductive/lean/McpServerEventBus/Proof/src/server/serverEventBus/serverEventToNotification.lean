import McpServerEventBus.TypeLemmas
import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs
import McpServerEventBus.Spec.src.server.serverEventBus.serverEventToNotification

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem serverEventToNotification.wp_proof :
    serverEventToNotification.spec (GF := GF) := by
  sorry

end

end McpServerEventBus.src.server.serverEventBus
