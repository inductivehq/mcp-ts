import McpMiddlewareNode.Spec.Intent.Boundaries
import McpMiddlewareNode.Spec.Intent.Predicates
import McpMiddlewareNode.Triple.server.server.middleware.originValidation.Triples.Defs

namespace McpMiddlewareNode.server.server.middleware.originValidation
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

end McpMiddlewareNode.server.server.middleware.originValidation
