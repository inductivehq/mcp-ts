import McpMiddlewareHono.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareHono.Spec.Effect
import McpMiddlewareHono.Spec.Intent.Boundaries
import McpMiddlewareHono.Spec.Intent.Predicates

namespace McpMiddlewareHono.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev originValidation.requires (_ : originValidation.Pre _root_.McpMiddlewareHono.Eff) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev originValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (honoBoundary : Intent.HonoBoundary)
    (s : originValidation.Post _root_.McpMiddlewareHono.Eff) : Prop :=
  ∀ s₀ c nextRel s₁ outcome, s.ret s₀ c nextRel s₁ outcome →
    Intent.honoOriginMiddlewareRelation urlBoundary (honoBoundary.header c (utf16 "origin")) s.old.allowedOriginHostnames
      s₀ c nextRel s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev originValidation.spec : Prop :=
  ∀ urlBoundary honoBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.HonoContract (GF := GF) honoBoundary →
    ∀ I, originValidation.triple (GF := GF) _root_.McpMiddlewareHono.Eff effOwn I .frozen
      originValidation.requires (originValidation.ensures urlBoundary honoBoundary)

end

end McpMiddlewareHono.src.middleware.originValidation
