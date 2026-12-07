import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.LADDER_ERROR_HTTP_STATUS
import McpInboundClassification.Spec.src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem LADDER_ERROR_HTTP_STATUS.wp_proof
    (_wp_HEADER_MISMATCH_ERROR_CODE : HEADER_MISMATCH_ERROR_CODE.spec (GF := GF)) :
    LADDER_ERROR_HTTP_STATUS.spec (GF := GF) := by
  iintro %post _ Hpost
  wp_rec
  wp_pures
  iapply wp_fupd
  wp_apply (wp_arrayLit [il_val((#(.str16 [0x2d, 0x33, 0x32, 0x37, 0x30, 0x30]), #(.int 400))), il_val((#(.str16 [0x2d, 0x33, 0x32, 0x36, 0x30, 0x30]), #(.int 400))), il_val((#(.str16 [0x2d, 0x33, 0x32, 0x36, 0x30, 0x31]), #(.int 404))), il_val((#(.str16 [0x2d, 0x33, 0x32, 0x30, 0x32, 0x32]), #(.int 400))), il_val((#(.str16 [0x2d, 0x33, 0x32, 0x30, 0x32, 0x31]), #(.int 400))), il_val((#(.str16 [0x2d, 0x33, 0x32, 0x30, 0x32, 0x30]), #(.int 400)))] (P := entryElem intElem) (ms := [([0x2d, 0x33, 0x32, 0x37, 0x30, 0x30], 400), ([0x2d, 0x33, 0x32, 0x36, 0x30, 0x30], 400), ([0x2d, 0x33, 0x32, 0x36, 0x30, 0x31], 404), ([0x2d, 0x33, 0x32, 0x30, 0x32, 0x32], 400), ([0x2d, 0x33, 0x32, 0x30, 0x32, 0x31], 400), ([0x2d, 0x33, 0x32, 0x30, 0x32, 0x30], 400)])) $$ [] with %location Harray
  · simp only [bigSepL2, entryElem, intElem]
    repeat' isplitr
    all_goals first | (iexists _; ipureintro; exact ⟨rfl, rfl⟩) | itrivial
  imod arrayAt_toPerm Perm.frozen $$ Harray with Harray
  imodintro
  iapply Hpost
  isplitl [Harray]
  · iexact Harray
  · ipureintro
    trivial

end

end McpInboundClassification.src.shared.inboundClassification
