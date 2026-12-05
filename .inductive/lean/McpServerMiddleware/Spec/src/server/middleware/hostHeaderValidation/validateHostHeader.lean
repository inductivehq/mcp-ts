import McpServerMiddleware.Spec.Intent.Boundaries
import McpServerMiddleware.Spec.Intent.Predicates
import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateHostHeader.requires (_ : validateHostHeader.Pre) : Prop := True

@[simp] abbrev validateHostHeader.ensures (urlBoundary : InductiveLean.Web.UrlBoundary) (s : validateHostHeader.Post) : Prop :=
  Intent.hostHeaderMissingRejected s.old.hostHeader s.ret ∧
  Intent.hostHeaderAllowlistEnforced urlBoundary s.old.hostHeader s.old.allowedHostnames s.ret

@[simp] abbrev validateHostHeader.throws (_ : validateHostHeader.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateHostHeader.spec : Prop :=
  ∀ urlBoundary, Intent.UrlContract (GF := GF) urlBoundary →
    ∀ p, validateHostHeader.triple (GF := GF) p validateHostHeader.requires
      (validateHostHeader.ensures urlBoundary) validateHostHeader.throws

end

end McpServerMiddleware.src.server.middleware.hostHeaderValidation
