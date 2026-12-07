import McpMiddlewareExpress.Triple.URL.Triples.Defs

namespace McpMiddlewareExpress.URL
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev protocol.requires (_ : protocol.Pre) : Prop := True

@[simp] abbrev protocol.ensures (_ : protocol.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `URL.protocol` has no body in the program, so nothing proves this spec. Every theorem that
reaches `URL.protocol` takes it as a hypothesis. -/
abbrev protocol.spec : Prop :=
  protocol.triple (GF := GF) protocol.requires protocol.ensures

end

end McpMiddlewareExpress.URL
