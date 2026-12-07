import McpProbeClassifier.Triple.Error.Triples.Defs

namespace McpProbeClassifier.Error
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev message.requires (_ : Error.message.Pre) : Prop := True

@[simp] abbrev message.ensures (_ : Error.message.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Error.message` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Error.message` takes it as a hypothesis. -/
abbrev message.spec : Prop :=
  Error.message.triple (GF := GF) Error.message.requires Error.message.ensures

end

end McpProbeClassifier.Error
