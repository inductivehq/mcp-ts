import McpMiddlewareHono.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Spec.Effect
import McpMiddlewareHono.Spec.Intent.Boundaries
import McpMiddlewareHono.Spec.Intent.Predicates

namespace McpMiddlewareHono.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostHostValidation.requires (_ : localhostHostValidation.Pre _root_.McpMiddlewareHono.Eff) : Prop := True

@[simp] abbrev localhostHostValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (honoBoundary : Intent.HonoBoundary)
    (s : localhostHostValidation.Post _root_.McpMiddlewareHono.Eff) : Prop :=
  ∀ s₀ c nextRel s₁ outcome, s.ret s₀ c nextRel s₁ outcome →
    Intent.honoHostMiddlewareRelation urlBoundary (honoBoundary.header c (utf16 "host")) Intent.localhostAllowlist
      s₀ c nextRel s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostHostValidation.spec : Prop :=
  ∀ urlBoundary honoBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.HonoContract (GF := GF) honoBoundary →
    ∀ I, localhostHostValidation.triple (GF := GF) _root_.McpMiddlewareHono.Eff effOwn I
      localhostHostValidation.requires (localhostHostValidation.ensures urlBoundary honoBoundary)

end

end McpMiddlewareHono.src.middleware.hostHeaderValidation
