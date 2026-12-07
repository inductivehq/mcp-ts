import McpMiddlewareExpress.Spec.Intent.Predicates
import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev localhostAllowedOrigins.requires (_ : localhostAllowedOrigins.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev localhostAllowedOrigins.ensures (s : localhostAllowedOrigins.Post) : Prop :=
  s.ret = Intent.localhostAllowlist

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev localhostAllowedOrigins.spec : Prop :=
  ∀ p, localhostAllowedOrigins.triple (GF := GF) p localhostAllowedOrigins.requires localhostAllowedOrigins.ensures

end

end McpMiddlewareExpress.server.server.middleware.originValidation
