import McpMiddlewareExpress.Triple.IncomingMessage.Triples.Defs

namespace McpMiddlewareExpress.IncomingMessage
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev headers.requires (_ : headers.Pre) : Prop := True

@[simp] abbrev headers.ensures (_ : headers.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `IncomingMessage.headers` has no body in the program, so nothing proves this spec. Every theorem
that reaches `IncomingMessage.headers` takes it as a hypothesis. -/
abbrev headers.spec : Prop :=
  headers.triple (GF := GF) headers.requires headers.ensures

end

end McpMiddlewareExpress.IncomingMessage
