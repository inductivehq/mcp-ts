import McpMiddlewareNode.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.Effect
import McpMiddlewareNode.Spec.Intent.Boundaries
import McpMiddlewareNode.Spec.Intent.Predicates

namespace McpMiddlewareNode.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev originValidation.requires (_ : originValidation.Pre _root_.McpMiddlewareNode.Eff) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev originValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (nodeBoundary : Intent.NodeBoundary)
    (s : originValidation.Post _root_.McpMiddlewareNode.Eff) : Prop :=
  ∀ s₀ req res s₁ outcome, s.ret s₀ req res s₁ outcome →
    Intent.nodeOriginGuardRelation urlBoundary (nodeBoundary.originHeader req) s.old.allowedOriginHostnames s₀ req res s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev originValidation.spec : Prop :=
  ∀ urlBoundary nodeBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.NodeContract (GF := GF) nodeBoundary →
    originValidation.triple (GF := GF) _root_.McpMiddlewareNode.Eff effOwn .frozen
      originValidation.requires (originValidation.ensures urlBoundary nodeBoundary)

end

end McpMiddlewareNode.src.middleware.originValidation
