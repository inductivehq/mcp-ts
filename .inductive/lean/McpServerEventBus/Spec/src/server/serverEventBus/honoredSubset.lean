import McpServerEventBus.Triple.src.server.serverEventBus.Triples.Defs

namespace McpServerEventBus.src.server.serverEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev honoredSubset.requires (_ : honoredSubset.Pre) : Prop := True

@[simp] abbrev honoredSubset.ensures (_ : honoredSubset.Post) : Prop := True

@[simp] abbrev honoredSubset.throws (_ : honoredSubset.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev honoredSubset.spec : Prop :=
  ∀ p, honoredSubset.triple (GF := GF) p honoredSubset.requires honoredSubset.ensures
    honoredSubset.throws

end

end McpServerEventBus.src.server.serverEventBus
