import McpInboundClassification.Triple.String.Triples.Defs

namespace McpInboundClassification.String
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev toUpperCase.requires (_ : toUpperCase.Pre) : Prop := True

@[simp] abbrev toUpperCase.ensures (_ : toUpperCase.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `String.toUpperCase` has no body in the program, so nothing proves this spec. Every theorem that
reaches `String.toUpperCase` takes it as a hypothesis. -/
abbrev toUpperCase.spec : Prop :=
  toUpperCase.triple (GF := GF) toUpperCase.requires toUpperCase.ensures

end

end McpInboundClassification.String
