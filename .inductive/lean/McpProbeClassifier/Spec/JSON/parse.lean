import McpProbeClassifier.Triple.JSON.Triples.Defs

namespace McpProbeClassifier.JSON
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev parse.requires (_ : parse.Pre) : Prop := True

@[simp] abbrev parse.ensures (_ : parse.Post) : Prop := True

@[simp] abbrev parse.throws (_ : parse.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `JSON.parse` has no body in the program, so nothing proves this spec. Every theorem that reaches
`JSON.parse` takes it as a hypothesis. -/
abbrev parse.spec : Prop :=
  parse.triple (GF := GF) parse.requires parse.ensures parse.throws

end

end McpProbeClassifier.JSON
