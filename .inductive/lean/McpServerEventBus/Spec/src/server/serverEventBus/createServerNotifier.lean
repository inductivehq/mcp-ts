import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev createServerNotifier.requires (_ : createServerNotifier.Pre) : Prop := True

@[simp] abbrev createServerNotifier.ensures (s : createServerNotifier.Post) : Prop :=
  s.ret.toolsChanged = s.old.bus.publish (.tools_list_changed none) ∧
  s.ret.promptsChanged = s.old.bus.publish (.prompts_list_changed none) ∧
  s.ret.resourcesChanged = s.old.bus.publish (.resources_list_changed none) ∧
  ∀ uri, s.ret.resourceUpdated uri = s.old.bus.publish (.resource_updated uri none)

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev createServerNotifier.spec : Prop :=
  createServerNotifier.triple (GF := GF) .frozen createServerNotifier.requires createServerNotifier.ensures

end

end McpServerEventBus.src.server.serverEventBus
