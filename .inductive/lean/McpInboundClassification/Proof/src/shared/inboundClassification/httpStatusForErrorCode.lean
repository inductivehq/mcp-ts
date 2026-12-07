import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.httpStatusForErrorCode
import McpInboundClassification.Spec.src.shared.inboundClassification.LADDER_ERROR_HTTP_STATUS

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem httpStatusForErrorCode.wp_proof
    (wp_LADDER_ERROR_HTTP_STATUS : LADDER_ERROR_HTTP_STATUS.spec (GF := GF)) :
    httpStatusForErrorCode.spec (GF := GF) := by
  intro code origin
  iintro %post ⟨%hOrigin, -⟩ Hpost
  wp_rec
  wp_pures
  rcases hOrigin with rfl | rfl
  · wp_pures
    wp_pure
    wp_pures
    wp_apply wp_LADDER_ERROR_HTTP_STATUS $$ [] with %table %tableModel Htable
    · ipureintro
      trivial
    wp_pures
    wp_apply (wp_checkReference_loc table (referenceTypeError none "get")) $$ [] with -
    · itrivial
    wp_pures
    wp_apply (wp_intToString code) $$ [] with -
    · itrivial
    wp_pures
    icases Htable with ⟨Htable, -⟩
    wp_apply (wp_recordGet (ownership := intElem) (models := tableModel) (key := intToUtf16 code) (Or.inr (intToUtf16_not_mem_objectPrototypeKeys code))) $$ [Htable] with %result Hresult
    · iexact Htable
    icases Hresult with ⟨Htable, Hresult⟩
    wp_pures
    rcases hLookup : List.lookup (intToUtf16 code) tableModel with _ | status
    · simp only [nullable]
      icases Hresult with %hUndefined
      subst hUndefined
      wp_pures
      wp_pure
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists 400
      ipureintro
      exact ⟨rfl, trivial⟩
    · simp only [nullable]
      icases Hresult with %hStatus
      subst hStatus
      wp_pures
      wp_pure
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists status
      ipureintro
      exact ⟨rfl, trivial⟩
  · wp_pures
    wp_pure
    wp_pures
    by_cases hCode : code = -32021
    · subst hCode
      simp
      wp_pure
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists 400
      ipureintro
      exact ⟨rfl, trivial⟩
    · simp [hCode]
      wp_pure
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists 200
      ipureintro
      exact ⟨rfl, trivial⟩

end

end McpInboundClassification.src.shared.inboundClassification
