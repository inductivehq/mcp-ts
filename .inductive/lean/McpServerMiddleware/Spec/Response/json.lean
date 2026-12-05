import McpServerMiddleware.Triple.Response.Triples.Defs

namespace McpServerMiddleware.Response
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev json.requires (_ : json.Pre) : Prop := True

@[simp] abbrev json.ensures (_ : json.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Response.json` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Response.json` takes it as a hypothesis. -/
abbrev json.spec : Prop :=
  json.triple (GF := GF) json.requires json.ensures

end

end McpServerMiddleware.Response
