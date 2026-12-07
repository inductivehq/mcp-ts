import McpMiddlewareNode.Triple.Writable.Triples.Defs

namespace McpMiddlewareNode.Writable
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev end_2.requires (_ : end_2.Pre) : Prop := True

@[simp] abbrev end_2.ensures (_ : end_2.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Writable.end` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Writable.end` takes it as a hypothesis. -/
abbrev end_2.spec : Prop :=
  end_2.triple (GF := GF) end_2.requires end_2.ensures

end

end McpMiddlewareNode.Writable
