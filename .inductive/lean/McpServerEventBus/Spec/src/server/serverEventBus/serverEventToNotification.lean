import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs
import McpServerEventBus.Spec.Intent.Predicates

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev serverEventToNotification.requires (s : serverEventToNotification.Pre) : Prop :=
  Intent.resourceUpdateParamsModeled s.event

@[simp] abbrev serverEventToNotification.ensures (s : serverEventToNotification.Post) : Prop :=
  Intent.serverEventMapsToNotification s.old.event s.ret

@[simp] abbrev serverEventToNotification.throws (_ : serverEventToNotification.Thrown) : Prop :=
  False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev serverEventToNotification.spec : Prop :=
  ∀ p, serverEventToNotification.triple (GF := GF) p serverEventToNotification.requires serverEventToNotification.ensures
    serverEventToNotification.throws

end

end McpServerEventBus.src.server.serverEventBus
