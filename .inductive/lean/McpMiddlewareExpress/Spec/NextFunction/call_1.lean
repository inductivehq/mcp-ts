import McpMiddlewareExpress.Triple.NextFunction.Triples.Defs

namespace McpMiddlewareExpress.NextFunction
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev call_1.requires (_ : call_1.Pre) : Prop := True

@[simp] abbrev call_1.ensures (_ : call_1.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `NextFunction.call` has no body in the program, so nothing proves this spec. Every theorem that
reaches `NextFunction.call` takes it as a hypothesis. -/
abbrev call_1.spec : Prop :=
  call_1.triple (GF := GF) call_1.requires call_1.ensures

end

end McpMiddlewareExpress.NextFunction
