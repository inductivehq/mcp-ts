import McpMiddlewareNode.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareNode.Spec.Effect
import McpMiddlewareNode.Spec.Intent.Boundaries
import McpMiddlewareNode.Spec.Intent.Predicates

namespace McpMiddlewareNode.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev hostHeaderValidation.requires (_ : hostHeaderValidation.Pre _root_.McpMiddlewareNode.Eff) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev hostHeaderValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (nodeBoundary : Intent.NodeBoundary)
    (s : hostHeaderValidation.Post _root_.McpMiddlewareNode.Eff) : Prop :=
  ∀ s₀ req res s₁ outcome, s.ret s₀ req res s₁ outcome →
    Intent.nodeHostGuardRelation urlBoundary (nodeBoundary.hostHeader req) s.old.allowedHostnames s₀ req res s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev hostHeaderValidation.spec : Prop :=
  ∀ urlBoundary nodeBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.NodeContract (GF := GF) nodeBoundary →
    hostHeaderValidation.triple (GF := GF) _root_.McpMiddlewareNode.Eff effOwn .frozen
      hostHeaderValidation.requires (hostHeaderValidation.ensures urlBoundary nodeBoundary)

end

end McpMiddlewareNode.src.middleware.hostHeaderValidation
