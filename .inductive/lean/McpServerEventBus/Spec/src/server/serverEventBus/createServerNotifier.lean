import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev createServerNotifier.requires (_ : createServerNotifier.Pre) : Prop := True

@[simp] abbrev createServerNotifier.ensures (_ : createServerNotifier.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev createServerNotifier.spec : Prop :=
  ∀ p, createServerNotifier.triple (GF := GF) p createServerNotifier.requires createServerNotifier.ensures

end

end McpServerEventBus.src.server.serverEventBus
