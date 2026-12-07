import McpMiddlewareExpress.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.Effect
import McpMiddlewareExpress.Spec.Intent.Boundaries
import McpMiddlewareExpress.Spec.Intent.Predicates

namespace McpMiddlewareExpress.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev originValidation.requires (_ : originValidation.Pre _root_.McpMiddlewareExpress.Eff) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev originValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (expressBoundary : Intent.ExpressBoundary)
    (s : originValidation.Post _root_.McpMiddlewareExpress.Eff) : Prop :=
  ∀ s₀ req res next s₁ outcome, s.ret s₀ req res next s₁ outcome →
    Intent.expressOriginMiddlewareRelation urlBoundary (expressBoundary.originHeader req) s.old.allowedOriginHostnames s₀ req res next s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev originValidation.spec : Prop :=
  ∀ urlBoundary expressBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.ExpressContract (GF := GF) expressBoundary →
    originValidation.triple (GF := GF) _root_.McpMiddlewareExpress.Eff effOwn .frozen
      originValidation.requires (originValidation.ensures urlBoundary expressBoundary)

end

end McpMiddlewareExpress.src.middleware.originValidation
