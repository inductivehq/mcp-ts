import InductiveLean.JsString
import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.originValidation.localhostAllowedOrigins

namespace McpMiddlewareExpress.server.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
theorem localhostAllowedOrigins.wp_proof :
    localhostAllowedOrigins.spec (GF := GF) := by
  intro permission
  iintro %post _ Hpost
  wp_rec
  wp_pures
  iapply wp_fupd
  wp_apply (wp_arrayLit [il_val(#(.str16 [0x6C, 0x6F, 0x63, 0x61, 0x6C, 0x68, 0x6F, 0x73, 0x74])), il_val(#(.str16 [0x31, 0x32, 0x37, 0x2E, 0x30, 0x2E, 0x30, 0x2E, 0x31])), il_val(#(.str16 [0x5B, 0x3A, 0x3A, 0x31, 0x5D]))] (P := strElem) (ms := [[0x6C, 0x6F, 0x63, 0x61, 0x6C, 0x68, 0x6F, 0x73, 0x74], [0x31, 0x32, 0x37, 0x2E, 0x30, 0x2E, 0x30, 0x2E, 0x31], [0x5B, 0x3A, 0x3A, 0x31, 0x5D]])) $$ [] with %location Harray
  · simp only [bigSepL2]
    ipureintro
    exact ⟨rfl, rfl, rfl, trivial⟩
  wp_pures
  imod arrayAt_toPerm permission $$ Harray with Harray
  imodintro
  iapply Hpost
  iframe Harray
  ipureintro
  rfl

end

end McpMiddlewareExpress.server.server.middleware.originValidation
