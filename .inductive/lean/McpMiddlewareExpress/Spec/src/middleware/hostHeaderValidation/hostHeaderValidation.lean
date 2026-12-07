import McpMiddlewareExpress.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Spec.Effect
import McpMiddlewareExpress.Spec.Intent.Boundaries
import McpMiddlewareExpress.Spec.Intent.Predicates

namespace McpMiddlewareExpress.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev hostHeaderValidation.requires (_ : hostHeaderValidation.Pre _root_.McpMiddlewareExpress.Eff) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev hostHeaderValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (expressBoundary : Intent.ExpressBoundary)
    (s : hostHeaderValidation.Post _root_.McpMiddlewareExpress.Eff) : Prop :=
  ∀ s₀ req res next s₁ outcome, s.ret s₀ req res next s₁ outcome →
    Intent.expressHostMiddlewareRelation urlBoundary (expressBoundary.hostHeader req) s.old.allowedHostnames s₀ req res next s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev hostHeaderValidation.spec : Prop :=
  ∀ urlBoundary expressBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.ExpressContract (GF := GF) expressBoundary →
    hostHeaderValidation.triple (GF := GF) _root_.McpMiddlewareExpress.Eff effOwn .frozen
      hostHeaderValidation.requires (hostHeaderValidation.ensures urlBoundary expressBoundary)

end

end McpMiddlewareExpress.src.middleware.hostHeaderValidation
