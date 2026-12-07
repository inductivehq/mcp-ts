import McpMiddlewareExpress.Triple.IncomingHttpHeaders.Triples.Defs

namespace McpMiddlewareExpress.IncomingHttpHeaders
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev host.requires (_ : host.Pre) : Prop := True

@[simp] abbrev host.ensures (_ : host.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `IncomingHttpHeaders.host` has no body in the program, so nothing proves this spec. Every
theorem that reaches `IncomingHttpHeaders.host` takes it as a hypothesis. -/
abbrev host.spec : Prop :=
  host.triple (GF := GF) host.requires host.ensures

end

end McpMiddlewareExpress.IncomingHttpHeaders
