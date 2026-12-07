import McpProbeClassifier.Triple.Error.Triples.Defs

namespace McpProbeClassifier.Error
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev instanceof.requires (_ : instanceof.Pre) : Prop := True

@[simp] abbrev instanceof.ensures (_ : instanceof.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Error.instanceof` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Error.instanceof` takes it as a hypothesis. -/
abbrev instanceof.spec : Prop :=
  instanceof.triple (GF := GF) instanceof.requires instanceof.ensures

end

end McpProbeClassifier.Error
