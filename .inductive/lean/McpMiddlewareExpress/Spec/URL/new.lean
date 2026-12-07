import McpMiddlewareExpress.Triple.URL.Triples.Defs

namespace McpMiddlewareExpress.URL
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev new.requires (_ : new.Pre) : Prop := True

@[simp] abbrev new.ensures (_ : new.Post) : Prop := True

@[simp] abbrev new.throws (_ : new.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `new URL` has no body in the program, so nothing proves this spec. Every theorem that reaches
`new URL` takes it as a hypothesis. -/
abbrev new.spec : Prop :=
  new.triple (GF := GF) new.requires new.ensures new.throws

end

end McpMiddlewareExpress.URL
