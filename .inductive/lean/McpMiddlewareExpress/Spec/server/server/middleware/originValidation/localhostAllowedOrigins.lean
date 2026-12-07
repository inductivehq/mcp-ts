import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev localhostAllowedOrigins.requires (_ : localhostAllowedOrigins.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev localhostAllowedOrigins.ensures (_ : localhostAllowedOrigins.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
/-- `localhostAllowedOrigins` is `--external`, so tsleanc checks only its signature. Nothing proves
this spec, and nothing checks the body of `localhostAllowedOrigins` against it. Every theorem that
reaches `localhostAllowedOrigins` takes it as a hypothesis. -/
abbrev localhostAllowedOrigins.spec : Prop :=
  ∀ p, localhostAllowedOrigins.triple (GF := GF) p localhostAllowedOrigins.requires localhostAllowedOrigins.ensures

end

end McpMiddlewareExpress.server.server.middleware.originValidation
