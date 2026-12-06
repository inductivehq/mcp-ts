import McpServerMiddleware.Triple.Request.Triples.Defs

namespace McpServerMiddleware.Request
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev headers.requires (_ : headers.Pre) : Prop := True

@[simp] abbrev headers.ensures (_ : headers.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Request.headers` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Request.headers` takes it as a hypothesis. -/
abbrev headers.spec : Prop :=
  headers.triple (GF := GF) headers.requires headers.ensures

end

end McpServerMiddleware.Request
