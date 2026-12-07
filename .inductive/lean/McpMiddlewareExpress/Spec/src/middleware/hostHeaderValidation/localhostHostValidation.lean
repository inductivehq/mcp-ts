import McpMiddlewareExpress.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Spec.Effect
import McpMiddlewareExpress.Spec.Intent.Boundaries
import McpMiddlewareExpress.Spec.Intent.Predicates

namespace McpMiddlewareExpress.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostHostValidation.requires (_ : localhostHostValidation.Pre _root_.McpMiddlewareExpress.Eff) : Prop := True

@[simp] abbrev localhostHostValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (expressBoundary : Intent.ExpressBoundary)
    (s : localhostHostValidation.Post _root_.McpMiddlewareExpress.Eff) : Prop :=
  ∀ s₀ req res next s₁ outcome, s.ret s₀ req res next s₁ outcome →
    Intent.expressHostMiddlewareRelation urlBoundary (expressBoundary.hostHeader req) Intent.localhostAllowlist s₀ req res next s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostHostValidation.spec : Prop :=
  ∀ urlBoundary expressBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.ExpressContract (GF := GF) expressBoundary →
    localhostHostValidation.triple (GF := GF) _root_.McpMiddlewareExpress.Eff effOwn
      localhostHostValidation.requires (localhostHostValidation.ensures urlBoundary expressBoundary)

end

end McpMiddlewareExpress.src.middleware.hostHeaderValidation
