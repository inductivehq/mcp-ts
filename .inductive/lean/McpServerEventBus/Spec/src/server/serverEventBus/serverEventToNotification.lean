import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev serverEventToNotification.requires (_ : serverEventToNotification.Pre) : Prop := True

@[simp] abbrev serverEventToNotification.ensures (_ : serverEventToNotification.Post) : Prop := True

@[simp] abbrev serverEventToNotification.throws (_ : serverEventToNotification.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev serverEventToNotification.spec : Prop :=
  ∀ p, serverEventToNotification.triple (GF := GF) p serverEventToNotification.requires serverEventToNotification.ensures
    serverEventToNotification.throws

end

end McpServerEventBus.src.server.serverEventBus
