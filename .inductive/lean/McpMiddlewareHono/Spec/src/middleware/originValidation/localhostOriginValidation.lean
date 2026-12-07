import McpMiddlewareHono.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareHono.Spec.Effect
import McpMiddlewareHono.Spec.Intent.Boundaries
import McpMiddlewareHono.Spec.Intent.Predicates

namespace McpMiddlewareHono.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostOriginValidation.requires (_ : localhostOriginValidation.Pre _root_.McpMiddlewareHono.Eff) : Prop := True

@[simp] abbrev localhostOriginValidation.ensures (urlBoundary : InductiveLean.Web.UrlBoundary)
    (honoBoundary : Intent.HonoBoundary)
    (s : localhostOriginValidation.Post _root_.McpMiddlewareHono.Eff) : Prop :=
  ∀ s₀ c nextRel s₁ outcome, s.ret s₀ c nextRel s₁ outcome →
    Intent.honoOriginMiddlewareRelation urlBoundary (honoBoundary.header c (utf16 "origin")) Intent.localhostAllowlist
      s₀ c nextRel s₁ outcome

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostOriginValidation.spec : Prop :=
  ∀ urlBoundary honoBoundary effOwn,
    Intent.UrlContract (GF := GF) urlBoundary →
    Intent.HonoContract (GF := GF) honoBoundary →
    ∀ I, localhostOriginValidation.triple (GF := GF) _root_.McpMiddlewareHono.Eff effOwn I
      localhostOriginValidation.requires (localhostOriginValidation.ensures urlBoundary honoBoundary)

end

end McpMiddlewareHono.src.middleware.originValidation
