import McpMiddlewareNode.TypeLemmas
import McpMiddlewareNode.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.src.middleware.originValidation.localhostOriginValidation
import McpMiddlewareNode.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareNode.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.server.server.middleware.originValidation.localhostAllowedOrigins

namespace McpMiddlewareNode.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem localhostOriginValidation.wp_proof
    (wp_originValidation : originValidation.spec (GF := GF))
    (h_localhostAllowedOrigins : server.server.middleware.originValidation.localhostAllowedOrigins.spec (GF := GF)) :
    localhostOriginValidation.spec (GF := GF) := by
  intro urlBoundary nodeBoundary effOwn hUrlContract hNodeContract
  iintro %post - Hpost
  wp_rec
  wp_pures
  wp_apply (h_localhostAllowedOrigins .frozen) $$ [] with %arrLoc %arrModel ⟨Harr, %hLocalEns⟩
  · ipureintro; trivial
  dsimp only [server.server.middleware.originValidation.localhostAllowedOrigins.ensures] at hLocalEns
  wp_pures
  wp_apply (wp_originValidation urlBoundary nodeBoundary effOwn hUrlContract hNodeContract arrLoc arrModel) $$ [Harr] with %ret1 %retM1 ⟨_, Hfn, %hOrigEns⟩
  · isplitl [Harr]
    · iexact Harr
    · ipureintro; trivial
  wp_pures
  iapply Hpost
  isplitl [Hfn]
  · iexact Hfn
  · ipureintro
    intro s₀ req res s₁ outcome hRet
    rw [← hLocalEns]
    exact hOrigEns s₀ req res s₁ outcome hRet

end

end McpMiddlewareNode.src.middleware.originValidation
