import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateHostHeader.requires (_ : validateHostHeader.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateHostHeader.ensures (_ : validateHostHeader.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
/-- `validateHostHeader` is `--external`, so tsleanc checks only its signature. Nothing proves this
spec, and nothing checks the body of `validateHostHeader` against it. Every theorem that reaches
`validateHostHeader` takes it as a hypothesis. -/
abbrev validateHostHeader.spec : Prop :=
  ∀ p, validateHostHeader.triple (GF := GF) p validateHostHeader.requires validateHostHeader.ensures

end

end McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
