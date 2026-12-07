import McpMiddlewareExpress.Triple.URL.Triples.Defs

namespace McpMiddlewareExpress.URL
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev hostname.requires (_ : hostname.Pre) : Prop := True

@[simp] abbrev hostname.ensures (_ : hostname.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `URL.hostname` has no body in the program, so nothing proves this spec. Every theorem that
reaches `URL.hostname` takes it as a hypothesis. -/
abbrev hostname.spec : Prop :=
  hostname.triple (GF := GF) hostname.requires hostname.ensures

end

end McpMiddlewareExpress.URL
