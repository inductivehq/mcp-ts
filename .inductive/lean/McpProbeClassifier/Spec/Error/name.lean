import McpProbeClassifier.Triple.Error.Triples.Defs

namespace McpProbeClassifier.Error
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev name.requires (_ : name.Pre) : Prop := True

@[simp] abbrev name.ensures (_ : name.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Error.name` has no body in the program, so nothing proves this spec. Every theorem that reaches
`Error.name` takes it as a hypothesis. -/
abbrev name.spec : Prop :=
  name.triple (GF := GF) name.requires name.ensures

end

end McpProbeClassifier.Error
