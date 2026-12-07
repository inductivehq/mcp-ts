import McpMiddlewareNode.TypeLemmas
import McpMiddlewareNode.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareNode.Spec.src.middleware.hostHeaderValidation.localhostHostValidation
import McpMiddlewareNode.Spec.src.middleware.hostHeaderValidation.hostHeaderValidation
import McpMiddlewareNode.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareNode.Spec.server.server.middleware.hostHeaderValidation.localhostAllowedHostnames

namespace McpMiddlewareNode.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem localhostHostValidation.wp_proof
    (wp_hostHeaderValidation : hostHeaderValidation.spec (GF := GF))
    (h_localhostAllowedHostnames : server.server.middleware.hostHeaderValidation.localhostAllowedHostnames.spec (GF := GF)) :
    localhostHostValidation.spec (GF := GF) := by
  iintro %post - Hpost
  wp_rec
  wp_pures
  wp_apply (h_localhostAllowedHostnames .frozen) $$ [] with %arrLoc %arrModel ⟨Harr, -⟩
  · ipureintro; trivial
  wp_pures
  wp_apply (wp_hostHeaderValidation arrLoc arrModel) $$ [Harr] with %ret1 %retM1 ⟨_, Hfn, -⟩
  · isplitl [Harr]
    · iexact Harr
    · ipureintro; trivial
  wp_pures
  iapply Hpost
  isplitl [Hfn]
  · iexact Hfn
  · ipureintro; trivial

end

end McpMiddlewareNode.src.middleware.hostHeaderValidation
