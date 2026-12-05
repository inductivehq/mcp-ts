import McpServerMiddleware.Triple.Headers.Triples.Defs

namespace McpServerMiddleware.Headers
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev get.requires (_ : get.Pre) : Prop := True

@[simp] abbrev get.ensures (_ : get.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Headers.get` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Headers.get` takes it as a hypothesis. -/
abbrev get.spec : Prop :=
  get.triple (GF := GF) get.requires get.ensures

end

end McpServerMiddleware.Headers
