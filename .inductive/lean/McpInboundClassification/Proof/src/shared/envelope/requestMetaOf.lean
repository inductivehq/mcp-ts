import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.requestMetaOf
import McpInboundClassification.Spec.src.shared.envelope.isPlainObject
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem requestMetaOf.wp_proof
    (wp_isPlainObject : isPlainObject.spec (GF := GF)) :
    requestMetaOf.spec (GF := GF) := by
  intro params paramsModel
  iintro %post ⟨#Hparams, %hNoForeign⟩ Hpost
  wp_rec
  wp_pures
  have hNotF : paramsModel.isForeign = false := UnknownNoForeign.not_foreign hNoForeign
  wp_apply (wp_isPlainObject params paramsModel) $$ [] with %isObj ⟨-, %hIsObj⟩
  · isplit
    · iexact Hparams
    · ipureintro; exact hNotF
  cases isObj with
  | false =>
    have hNotObj : ¬ (∃ entries, paramsModel = .object entries) := by
      intro ⟨entries, hEq⟩
      have hT := hIsObj.2 ⟨entries, hEq⟩
      cases hT
    wp_pures
    imodintro; iapply Hpost; ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitr; · iexact Hparams
    isplitr; · simp only [nullable_none]; itrivial
    ipureintro; right; refine ⟨rfl, ?_⟩
    intro metaEntries ⟨paramEntries, hEq, _⟩
    exact hNotObj ⟨paramEntries, hEq⟩
  | true =>
    obtain ⟨paramEntries, rfl⟩ := hIsObj.1 rfl
    ihave #Hcopy := Hparams
    iunfold unknownAt at Hparams
    icases Hparams with ⟨%cell, %values, ⟨%rfl, %hKeys⟩, Hcell, Hentries⟩
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures
    have hMetaKeyEq : ([0x5F, 0x6D, 0x65, 0x74, 0x61] : List UInt16) = utf16 "_meta" := by decide
    have hMetaKeyNotProto : ([0x5F, 0x6D, 0x65, 0x74, 0x61] : List UInt16) ∉ objectPrototypeKeys := by decide
    wp_apply (wp_unknownGet (v := il_val(#(.loc cell))) (es := paramEntries) (k := [0x5F, 0x6D, 0x65, 0x74, 0x61]) (Or.inr hMetaKeyNotProto))
        $$ [] with %metaVal ⟨-, #Hmeta⟩
    · iexact Hcopy
    rw [hMetaKeyEq]
    wp_pures
    have hMetaNoForeign : McpInboundClassification.Intent.UnknownNoForeign ((Unknown.object paramEntries).get (utf16 "_meta")) :=
      UnknownNoForeign.get hNoForeign (utf16 "_meta")
    have hMetaNotF : ((Unknown.object paramEntries).get (utf16 "_meta")).isForeign = false :=
      UnknownNoForeign.not_foreign hMetaNoForeign
    wp_apply (wp_isPlainObject metaVal ((Unknown.object paramEntries).get (utf16 "_meta"))) $$ [] with %metaIsObj ⟨-, %hMetaIsObj⟩
    · isplit
      · iexact Hmeta
      · ipureintro; exact hMetaNotF
    cases metaIsObj with
    | false =>
      have hNotMetaObj : ¬ (∃ entries, (Unknown.object paramEntries).get (utf16 "_meta") = .object entries) := by
        intro ⟨entries, hEq⟩
        have hT := hMetaIsObj.2 ⟨entries, hEq⟩
        cases hT
      wp_pures; imodintro; iapply Hpost; ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      isplitr; · iexact Hcopy
      isplitr; · simp only [nullable_none]; itrivial
      ipureintro; right; refine ⟨rfl, ?_⟩
      intro metaEntries ⟨pe, hPe, hLook⟩
      injection hPe with hPeEq
      subst hPeEq
      apply hNotMetaObj
      exact ⟨metaEntries, by simp [Unknown.get, hLook]⟩
    | true =>
      obtain ⟨metaEntries, hMetaEq⟩ := hMetaIsObj.1 rfl
      have hLookMeta : paramEntries.lookup (utf16 "_meta") = some (.object metaEntries) := by
        simp only [Unknown.get] at hMetaEq
        cases hL : paramEntries.lookup (utf16 "_meta") with
        | none => rw [hL] at hMetaEq; cases hMetaEq
        | some v => rw [hL] at hMetaEq; simp only [Option.getD_some] at hMetaEq; rw [hMetaEq]
      wp_pures; imodintro; iapply Hpost; ileft
      iexists metaVal, (some (.object metaEntries))
      isplitr; · ipureintro; rfl
      isplitr; · iexact Hcopy
      isplitr
      · simp only [nullable_some]; rw [← hMetaEq]; iexact Hmeta
      ipureintro; left
      refine ⟨metaEntries, rfl, paramEntries, rfl, hLookMeta⟩

end

end McpInboundClassification.src.shared.envelope
