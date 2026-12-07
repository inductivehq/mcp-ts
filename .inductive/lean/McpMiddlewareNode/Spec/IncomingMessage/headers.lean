import McpMiddlewareNode.Triple.IncomingMessage.Triples.Defs

namespace McpMiddlewareNode.IncomingMessage
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev headers.requires (_ : IncomingMessage.headers.Pre) : Prop := True

@[simp] abbrev headers.ensures (_ : IncomingMessage.headers.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `IncomingMessage.headers` has no body in the program, so nothing proves this spec. Every theorem
that reaches `IncomingMessage.headers` takes it as a hypothesis. -/
abbrev headers.spec : Prop :=
  IncomingMessage.headers.triple (GF := GF) IncomingMessage.headers.requires IncomingMessage.headers.ensures

end

end McpMiddlewareNode.IncomingMessage
