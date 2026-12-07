import McpMiddlewareExpress.Spec.Intent.Boundaries
import McpMiddlewareExpress.Spec.Intent.Predicates
import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateOriginHeader.requires (_ : validateOriginHeader.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateOriginHeader.ensures (urlBoundary : InductiveLean.Web.UrlBoundary) (s : validateOriginHeader.Post) : Prop :=
  Intent.originHeaderAbsentAllowed s.old.originHeader s.ret ∧
  Intent.originHeaderUnparseableDenied urlBoundary s.old.originHeader s.ret ∧
  Intent.originAllowlistAndSchemeRules urlBoundary s.old.originHeader s.old.allowedOriginHostnames s.ret

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateOriginHeader.throws (_ : validateOriginHeader.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev validateOriginHeader.spec : Prop :=
  ∀ urlBoundary, Intent.UrlContract (GF := GF) urlBoundary →
    ∀ p, validateOriginHeader.triple (GF := GF) p validateOriginHeader.requires
      (validateOriginHeader.ensures urlBoundary) validateOriginHeader.throws

end

end McpMiddlewareExpress.server.server.middleware.originValidation
