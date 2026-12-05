import McpServerMiddleware.Spec.Intent.Boundaries
import McpServerMiddleware.Spec.Intent.Predicates
import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev hostHeaderValidationResponse.requires (s : hostHeaderValidationResponse.Pre) : Prop :=
  Intent.IsNonNullish s.req

@[simp] abbrev hostHeaderValidationResponse.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (fetchBoundary : InductiveLean.Web.FetchBoundary) (s : hostHeaderValidationResponse.Post) : Prop :=
  Intent.hostResponseForbidsInvalidHost urlBoundary fetchBoundary s.old.req s.old.allowedHostnames s.ret

@[simp] abbrev hostHeaderValidationResponse.throws (_ : hostHeaderValidationResponse.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev hostHeaderValidationResponse.spec : Prop :=
  ∀ urlBoundary fetchBoundary, Intent.UrlContract (GF := GF) urlBoundary →
    Intent.FetchContract (GF := GF) fetchBoundary →
    ∀ p, hostHeaderValidationResponse.triple (GF := GF) p hostHeaderValidationResponse.requires
      (hostHeaderValidationResponse.ensures urlBoundary fetchBoundary) hostHeaderValidationResponse.throws

end

end McpServerMiddleware.src.server.middleware.hostHeaderValidation
