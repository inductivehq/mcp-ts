import McpServerMiddleware.Spec.Intent.Boundaries
import McpServerMiddleware.Spec.Intent.Predicates
import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateOriginHeader.requires (_ : validateOriginHeader.Pre) : Prop := True

@[simp] abbrev validateOriginHeader.ensures (urlBoundary : InductiveLean.Web.UrlBoundary) (s : validateOriginHeader.Post) : Prop :=
  Intent.originHeaderAbsentAllowed s.old.originHeader s.ret ∧
  Intent.originHeaderUnparseableDenied urlBoundary s.old.originHeader s.ret ∧
  Intent.originAllowlistAndSchemeRules urlBoundary s.old.originHeader s.old.allowedOriginHostnames s.ret

@[simp] abbrev validateOriginHeader.throws (_ : validateOriginHeader.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateOriginHeader.spec : Prop :=
  ∀ urlBoundary, Intent.UrlContract (GF := GF) urlBoundary →
    ∀ p, validateOriginHeader.triple (GF := GF) p validateOriginHeader.requires
      (validateOriginHeader.ensures urlBoundary) validateOriginHeader.throws

end

end McpServerMiddleware.src.server.middleware.originValidation
