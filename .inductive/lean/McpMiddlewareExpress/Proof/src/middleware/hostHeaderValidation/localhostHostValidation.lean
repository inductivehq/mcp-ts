import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Spec.src.middleware.hostHeaderValidation.localhostHostValidation
import McpMiddlewareExpress.Spec.src.middleware.hostHeaderValidation.hostHeaderValidation
import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.hostHeaderValidation.localhostAllowedHostnames

namespace McpMiddlewareExpress.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem localhostHostValidation.wp_proof
    (wp_hostHeaderValidation : hostHeaderValidation.spec (GF := GF))
    (h_localhostAllowedHostnames : server.server.middleware.hostHeaderValidation.localhostAllowedHostnames.spec (GF := GF)) :
    localhostHostValidation.spec (GF := GF) := by
  intro urlBoundary expressBoundary effOwn hUrlContract hExpressContract
  iintro %post - Hpost
  wp_rec
  wp_pures
  wp_apply (h_localhostAllowedHostnames .frozen) $$ [] with %arrLoc %arrModel ⟨Harr, %hLocalEns⟩
  · ipureintro; trivial
  dsimp only [server.server.middleware.hostHeaderValidation.localhostAllowedHostnames.ensures] at hLocalEns
  wp_pures
  wp_apply (wp_hostHeaderValidation urlBoundary expressBoundary effOwn hUrlContract hExpressContract arrLoc arrModel) $$ [Harr] with %ret1 %retM1 ⟨_, Hfn, %hHostEns⟩
  · isplitl [Harr]
    · iexact Harr
    · ipureintro; trivial
  wp_pures
  iapply Hpost
  isplitl [Hfn]
  · iexact Hfn
  · ipureintro
    intro s₀ req res next s₁ outcome hRet
    rw [← hLocalEns]
    exact hHostEns s₀ req res next s₁ outcome hRet

end

end McpMiddlewareExpress.src.middleware.hostHeaderValidation
