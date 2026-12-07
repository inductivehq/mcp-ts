import McpMiddlewareExpress.Spec.Intent.Predicates
import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev localhostAllowedHostnames.requires (_ : localhostAllowedHostnames.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev localhostAllowedHostnames.ensures (s : localhostAllowedHostnames.Post) : Prop :=
  s.ret = Intent.localhostAllowlist

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev localhostAllowedHostnames.spec : Prop :=
  ∀ p, localhostAllowedHostnames.triple (GF := GF) p localhostAllowedHostnames.requires localhostAllowedHostnames.ensures

end

end McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
