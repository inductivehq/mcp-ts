import McpMiddlewareNode.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareNode.Spec.Effect
import McpMiddlewareNode.Spec.Intent.Boundaries
import McpMiddlewareNode.Spec.Intent.Predicates

namespace McpMiddlewareNode.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostHostValidation.requires (_ : localhostHostValidation.Pre _root_.McpMiddlewareNode.Eff) : Prop := True

@[simp] abbrev localhostHostValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (nodeBoundary : Intent.NodeBoundary)
    (s : localhostHostValidation.Post _root_.McpMiddlewareNode.Eff) : Prop :=
  ∀ s₀ req res s₁ outcome, s.ret s₀ req res s₁ outcome →
    Intent.nodeHostGuardRelation urlBoundary (nodeBoundary.hostHeader req) Intent.localhostAllowlist s₀ req res s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostHostValidation.spec : Prop :=
  ∀ urlBoundary nodeBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.NodeContract (GF := GF) nodeBoundary →
    localhostHostValidation.triple (GF := GF) _root_.McpMiddlewareNode.Eff effOwn
      localhostHostValidation.requires (localhostHostValidation.ensures urlBoundary nodeBoundary)

end

end McpMiddlewareNode.src.middleware.hostHeaderValidation
