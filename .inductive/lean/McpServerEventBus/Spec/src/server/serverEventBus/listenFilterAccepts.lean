import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev listenFilterAccepts.requires (_ : listenFilterAccepts.Pre) : Prop := True

@[simp] abbrev listenFilterAccepts.ensures (_ : listenFilterAccepts.Post) : Prop := True

@[simp] abbrev listenFilterAccepts.throws (_ : listenFilterAccepts.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev listenFilterAccepts.spec : Prop :=
  ∀ p, listenFilterAccepts.triple (GF := GF) p listenFilterAccepts.requires listenFilterAccepts.ensures
    listenFilterAccepts.throws

end

end McpServerEventBus.src.server.serverEventBus
