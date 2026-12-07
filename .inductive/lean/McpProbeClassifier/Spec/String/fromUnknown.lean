import McpProbeClassifier.Triple.String.Triples.Defs

namespace McpProbeClassifier.String
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev fromUnknown.requires (_ : fromUnknown.Pre) : Prop := True

@[simp] abbrev fromUnknown.ensures (_ : fromUnknown.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `String` has no body in the program, so nothing proves this spec. Every theorem that reaches
`String` takes it as a hypothesis. -/
abbrev fromUnknown.spec : Prop :=
  fromUnknown.triple (GF := GF) fromUnknown.requires fromUnknown.ensures

end

end McpProbeClassifier.String
