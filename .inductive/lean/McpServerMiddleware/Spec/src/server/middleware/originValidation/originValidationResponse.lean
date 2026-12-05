import McpServerMiddleware.Spec.Intent.Boundaries
import McpServerMiddleware.Spec.Intent.Predicates
import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev originValidationResponse.requires (s : originValidationResponse.Pre) : Prop :=
  Intent.IsNonNullish s.req

@[simp] abbrev originValidationResponse.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (fetchBoundary : InductiveLean.Web.FetchBoundary) (s : originValidationResponse.Post) : Prop :=
  Intent.originResponseForbidsInvalidOrigin urlBoundary fetchBoundary s.old.req s.old.allowedOriginHostnames s.ret

@[simp] abbrev originValidationResponse.throws (_ : originValidationResponse.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev originValidationResponse.spec : Prop :=
  ∀ urlBoundary fetchBoundary, Intent.UrlContract (GF := GF) urlBoundary →
    Intent.FetchContract (GF := GF) fetchBoundary →
    ∀ p, originValidationResponse.triple (GF := GF) p originValidationResponse.requires
      (originValidationResponse.ensures urlBoundary fetchBoundary) originValidationResponse.throws

end

end McpServerMiddleware.src.server.middleware.originValidation
