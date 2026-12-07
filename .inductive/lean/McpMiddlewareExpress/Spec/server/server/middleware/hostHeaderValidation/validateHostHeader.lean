import McpMiddlewareExpress.Spec.Intent.Boundaries
import McpMiddlewareExpress.Spec.Intent.Predicates
import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateHostHeader.requires (_ : validateHostHeader.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateHostHeader.ensures (urlBoundary : InductiveLean.Web.UrlBoundary) (s : validateHostHeader.Post) : Prop :=
  Intent.hostHeaderMissingRejected s.old.hostHeader s.ret ∧
  Intent.hostHeaderAllowlistEnforced urlBoundary s.old.hostHeader s.old.allowedHostnames s.ret

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateHostHeader.throws (_ : validateHostHeader.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev validateHostHeader.spec : Prop :=
  ∀ urlBoundary, Intent.UrlContract (GF := GF) urlBoundary →
    ∀ p, validateHostHeader.triple (GF := GF) p validateHostHeader.requires
      (validateHostHeader.ensures urlBoundary) validateHostHeader.throws

end

end McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
