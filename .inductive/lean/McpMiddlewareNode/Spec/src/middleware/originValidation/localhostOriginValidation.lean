import McpMiddlewareNode.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.Effect
import McpMiddlewareNode.Spec.Intent.Boundaries
import McpMiddlewareNode.Spec.Intent.Predicates

namespace McpMiddlewareNode.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostOriginValidation.requires (_ : localhostOriginValidation.Pre _root_.McpMiddlewareNode.Eff) : Prop := True

@[simp] abbrev localhostOriginValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (nodeBoundary : Intent.NodeBoundary)
    (s : localhostOriginValidation.Post _root_.McpMiddlewareNode.Eff) : Prop :=
  ∀ s₀ req res s₁ outcome, s.ret s₀ req res s₁ outcome →
    Intent.nodeOriginGuardRelation urlBoundary (nodeBoundary.originHeader req) Intent.localhostAllowlist s₀ req res s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostOriginValidation.spec : Prop :=
  ∀ urlBoundary nodeBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.NodeContract (GF := GF) nodeBoundary →
    localhostOriginValidation.triple (GF := GF) _root_.McpMiddlewareNode.Eff effOwn
      localhostOriginValidation.requires (localhostOriginValidation.ensures urlBoundary nodeBoundary)

end

end McpMiddlewareNode.src.middleware.originValidation
