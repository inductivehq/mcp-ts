import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev localhostAllowedHostnames.requires (_ : localhostAllowedHostnames.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev localhostAllowedHostnames.ensures (_ : localhostAllowedHostnames.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
/-- `localhostAllowedHostnames` is `--external`, so tsleanc checks only its signature. Nothing
proves this spec, and nothing checks the body of `localhostAllowedHostnames` against it. Every
theorem that reaches `localhostAllowedHostnames` takes it as a hypothesis. -/
abbrev localhostAllowedHostnames.spec : Prop :=
  ∀ p, localhostAllowedHostnames.triple (GF := GF) p localhostAllowedHostnames.requires localhostAllowedHostnames.ensures

end

end McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
