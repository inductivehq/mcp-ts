import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.src.middleware.originValidation.localhostOriginValidation
import McpMiddlewareExpress.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.originValidation.localhostAllowedOrigins

namespace McpMiddlewareExpress.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem localhostOriginValidation.wp_proof
    (wp_originValidation : originValidation.spec (GF := GF))
    (h_localhostAllowedOrigins : server.server.middleware.originValidation.localhostAllowedOrigins.spec (GF := GF)) :
    localhostOriginValidation.spec (GF := GF) := by
  iintro %post - Hpost
  wp_rec
  wp_pures
  wp_apply (h_localhostAllowedOrigins .frozen) $$ [] with %arrLoc %arrModel ⟨Harr, -⟩
  · ipureintro; trivial
  wp_pures
  wp_apply (wp_originValidation arrLoc arrModel) $$ [Harr] with %ret1 %retM1 ⟨_, Hfn, -⟩
  · isplitl [Harr]
    · iexact Harr
    · ipureintro; trivial
  wp_pures
  iapply Hpost
  isplitl [Hfn]
  · iexact Hfn
  · ipureintro; trivial

end

end McpMiddlewareExpress.src.middleware.originValidation
