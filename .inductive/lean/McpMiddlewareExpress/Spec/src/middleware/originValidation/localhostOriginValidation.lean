import McpMiddlewareExpress.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.Effect
import McpMiddlewareExpress.Spec.Intent.Boundaries
import McpMiddlewareExpress.Spec.Intent.Predicates

namespace McpMiddlewareExpress.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostOriginValidation.requires (_ : localhostOriginValidation.Pre _root_.McpMiddlewareExpress.Eff) : Prop := True

@[simp] abbrev localhostOriginValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (expressBoundary : Intent.ExpressBoundary)
    (s : localhostOriginValidation.Post _root_.McpMiddlewareExpress.Eff) : Prop :=
  ∀ s₀ req res next s₁ outcome, s.ret s₀ req res next s₁ outcome →
    Intent.expressOriginMiddlewareRelation urlBoundary (expressBoundary.originHeader req) Intent.localhostAllowlist s₀ req res next s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostOriginValidation.spec : Prop :=
  ∀ urlBoundary expressBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.ExpressContract (GF := GF) expressBoundary →
    localhostOriginValidation.triple (GF := GF) _root_.McpMiddlewareExpress.Eff effOwn
      localhostOriginValidation.requires (localhostOriginValidation.ensures urlBoundary expressBoundary)

end

end McpMiddlewareExpress.src.middleware.originValidation
