import McpMiddlewareHono.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Spec.Effect
import McpMiddlewareHono.Spec.Intent.Boundaries
import McpMiddlewareHono.Spec.Intent.Predicates

namespace McpMiddlewareHono.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev hostHeaderValidation.requires (_ : hostHeaderValidation.Pre _root_.McpMiddlewareHono.Eff) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev hostHeaderValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (honoBoundary : Intent.HonoBoundary)
    (s : hostHeaderValidation.Post _root_.McpMiddlewareHono.Eff) : Prop :=
  ∀ s₀ c nextRel s₁ outcome, s.ret s₀ c nextRel s₁ outcome →
    Intent.honoHostMiddlewareRelation urlBoundary (honoBoundary.header c (utf16 "host")) s.old.allowedHostnames
      s₀ c nextRel s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev hostHeaderValidation.spec : Prop :=
  ∀ urlBoundary honoBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.HonoContract (GF := GF) honoBoundary →
    ∀ I, hostHeaderValidation.triple (GF := GF) _root_.McpMiddlewareHono.Eff effOwn I .frozen
      hostHeaderValidation.requires (hostHeaderValidation.ensures urlBoundary honoBoundary)

end

end McpMiddlewareHono.src.middleware.hostHeaderValidation
