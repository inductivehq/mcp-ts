import McpMiddlewareExpress.Triple.IncomingHttpHeaders.Triples.Defs

namespace McpMiddlewareExpress.IncomingHttpHeaders
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev origin.requires (_ : origin.Pre) : Prop := True

@[simp] abbrev origin.ensures (_ : origin.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `IncomingHttpHeaders.origin` has no body in the program, so nothing proves this spec. Every
theorem that reaches `IncomingHttpHeaders.origin` takes it as a hypothesis. -/
abbrev origin.spec : Prop :=
  origin.triple (GF := GF) origin.requires origin.ensures

end

end McpMiddlewareExpress.IncomingHttpHeaders
