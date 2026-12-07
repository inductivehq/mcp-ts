import McpMiddlewareHono.TypeLemmas
import McpMiddlewareHono.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareHono.Spec.src.middleware.originValidation.localhostOriginValidation
import McpMiddlewareHono.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareHono.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareHono.Spec.server.server.middleware.originValidation.localhostAllowedOrigins

namespace McpMiddlewareHono.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem localhostOriginValidation.wp_proof
    (wp_originValidation : originValidation.spec (GF := GF))
    (h_localhostAllowedOrigins : server.server.middleware.originValidation.localhostAllowedOrigins.spec (GF := GF)) :
    localhostOriginValidation.spec (GF := GF) := by
  intro urlBoundary honoBoundary effOwn hUrlContract hHonoContract I γ turn
  iintro %post ⟨#Hlock, Hlocked, HI, -⟩ Hpost
  wp_rec
  wp_pures
  wp_apply (h_localhostAllowedOrigins .frozen) $$ [] with %arrLoc %arrModel ⟨Harr, %hLocalEns⟩
  · ipureintro; trivial
  dsimp only [server.server.middleware.originValidation.localhostAllowedOrigins.ensures] at hLocalEns
  wp_pures
  wp_apply (wp_originValidation urlBoundary honoBoundary effOwn hUrlContract hHonoContract I γ turn arrLoc arrModel) $$ [Hlocked HI Harr]
    with %ret1 %retM1 ⟨Hlocked, HI, _, Hfn, %hOrigEns⟩
  · iframe Hlock Hlocked HI
    isplitl [Harr]
    · iexact Harr
    · ipureintro; trivial
  wp_pures
  iapply Hpost
  iframe Hlocked HI Hfn
  ipureintro
  intro s₀ c nextRel s₁ outcome hRet
  rw [← hLocalEns]
  exact hOrigEns s₀ c nextRel s₁ outcome hRet

end

end McpMiddlewareHono.src.middleware.originValidation
