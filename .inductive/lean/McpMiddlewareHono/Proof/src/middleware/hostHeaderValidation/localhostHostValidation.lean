import McpMiddlewareHono.TypeLemmas
import McpMiddlewareHono.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Spec.src.middleware.hostHeaderValidation.localhostHostValidation
import McpMiddlewareHono.Spec.src.middleware.hostHeaderValidation.hostHeaderValidation
import McpMiddlewareHono.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Spec.server.server.middleware.hostHeaderValidation.localhostAllowedHostnames

namespace McpMiddlewareHono.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem localhostHostValidation.wp_proof
    (wp_hostHeaderValidation : hostHeaderValidation.spec (GF := GF))
    (h_localhostAllowedHostnames : server.server.middleware.hostHeaderValidation.localhostAllowedHostnames.spec (GF := GF)) :
    localhostHostValidation.spec (GF := GF) := by
  intro urlBoundary honoBoundary effOwn hUrlContract hHonoContract I γ turn
  iintro %post ⟨#Hlock, Hlocked, HI, -⟩ Hpost
  wp_rec
  wp_pures
  wp_apply (h_localhostAllowedHostnames .frozen) $$ [] with %arrLoc %arrModel ⟨Harr, %hLocalEns⟩
  · ipureintro; trivial
  dsimp only [server.server.middleware.hostHeaderValidation.localhostAllowedHostnames.ensures] at hLocalEns
  wp_pures
  wp_apply (wp_hostHeaderValidation urlBoundary honoBoundary effOwn hUrlContract hHonoContract I γ turn arrLoc arrModel) $$ [Hlocked HI Harr]
    with %ret1 %retM1 ⟨Hlocked, HI, _, Hfn, %hHostEns⟩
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
  exact hHostEns s₀ c nextRel s₁ outcome hRet

end

end McpMiddlewareHono.src.middleware.hostHeaderValidation
