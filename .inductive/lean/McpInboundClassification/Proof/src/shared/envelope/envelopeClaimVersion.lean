import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.envelopeClaimVersion
import McpInboundClassification.Spec.src.shared.envelope.requestMetaOf
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject
import McpInboundClassification.Triple.core.constants.Triples.Defs
import McpInboundClassification.Spec.core.constants.PROTOCOL_VERSION_META_KEY

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem envelopeClaimVersion.wp_proof
    (wp_requestMetaOf : requestMetaOf.spec (GF := GF))
    (wp_PROTOCOL_VERSION_META_KEY : core.constants.PROTOCOL_VERSION_META_KEY.spec (GF := GF)) :
    envelopeClaimVersion.spec (GF := GF) := by
  intro params paramsModel
  iintro %post ⟨#Hparams, %hNoForeign⟩ Hpost
  wp_rec
  wp_pures
  wp_apply (wp_requestMetaOf params paramsModel) $$ [] with %metaOut HmetaOut
  · isplit
    · iexact Hparams
    · ipureintro; exact hNoForeign
  icases HmetaOut with (⟨%metaVal, %metaOpt, %rfl, -, HmetaNullable, %hMetaEns⟩ | ⟨%thrown, %rfl, -, %hMetaThrows⟩)
  · cases metaOpt with
    | none =>
      isimp only [nullable_none] at HmetaNullable
      icases HmetaNullable with %rfl
      wp_pures; imodintro; iapply Hpost; ileft
      iexists none
      isplitr; · ipureintro; rfl
      isplitr; · iexact Hparams
      ipureintro; intro claimed; constructor <;> intro h
      · cases h
      · rcases h with ⟨metaEntries, hME, _⟩
        rcases hMetaEns with ⟨_, hNone, _⟩ | ⟨_, hNone⟩
        · cases hNone
        · exact False.elim (hNone metaEntries hME)
    | some metaModel =>
      isimp only [nullable_some] at HmetaNullable
      rcases hMetaEns with ⟨metaEntries, hSomeEq, hME⟩ | ⟨hNone, _⟩
      · injection hSomeEq with hModelEq
        subst hModelEq
        ihave #HmetaCopy := HmetaNullable
        ihave #HmetaUnfold := HmetaCopy
        iunfold unknownAt at HmetaUnfold
        icases HmetaUnfold with ⟨%metaLoc, %metaVals, ⟨%rfl, %hMetaKeys⟩, HmetaCell, HmetaEntries⟩
        wp_pures
        wp_apply wp_PROTOCOL_VERSION_META_KEY $$ [] with %keyStr ⟨%hKeyStr, -⟩
        · ipureintro; trivial
        subst hKeyStr
        wp_pures
        have hKeyEq : McpInboundClassification.Intent.protocolVersionMetaKey = [0x69, 0x6F, 0x2E, 0x6D, 0x6F, 0x64, 0x65, 0x6C, 0x63, 0x6F, 0x6E, 0x74, 0x65, 0x78, 0x74, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E] := by decide
        have hKeyNotProto : ([0x69, 0x6F, 0x2E, 0x6D, 0x6F, 0x64, 0x65, 0x6C, 0x63, 0x6F, 0x6E, 0x74, 0x65, 0x78, 0x74, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E] : List UInt16) ∉ objectPrototypeKeys := by decide
        wp_apply (wp_unknownGet (v := il_val(#(.loc metaLoc))) (es := metaEntries)
            (k := [0x69, 0x6F, 0x2E, 0x6D, 0x6F, 0x64, 0x65, 0x6C, 0x63, 0x6F, 0x6E, 0x74, 0x65, 0x78, 0x74, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]) (Or.inr hKeyNotProto)) $$ [] with %valOut ⟨-, #HvalOut⟩
        · iexact HmetaCopy
        isimp only [← hKeyEq] at HvalOut
        have hValNoForeign : McpInboundClassification.Intent.UnknownNoForeign ((Unknown.object metaEntries).get McpInboundClassification.Intent.protocolVersionMetaKey) := by
          rcases hME with ⟨paramEntries, hPE, hLook⟩
          have hPEEntries : McpInboundClassification.Intent.UnknownNoForeignEntries paramEntries := by
            dsimp only at hPE hNoForeign; rw [hPE] at hNoForeign; exact hNoForeign
          have hMetaNoForeign := UnknownNoForeign.entries_lookup hPEEntries hLook
          exact UnknownNoForeign.get hMetaNoForeign McpInboundClassification.Intent.protocolVersionMetaKey
        have hNotF := UnknownNoForeign.not_foreign hValNoForeign
        have hUnique : ∀ me', McpInboundClassification.Intent.MetaEntriesOf paramsModel me' → me' = metaEntries := by
          intro me' hME'
          rcases hME with ⟨pe, hPE, hLook⟩
          rcases hME' with ⟨pe', hPE', hLook'⟩
          dsimp only at hPE hPE'; rw [hPE] at hPE'
          injection hPE' with hEqPE
          subst hEqPE
          rw [hLook] at hLook'
          injection hLook' with hEqObj
          injection hEqObj with hEqME
          exact hEqME.symm
        cases hFieldModel : (Unknown.object metaEntries).get McpInboundClassification.Intent.protocolVersionMetaKey with
        | foreign _ => simp [hFieldModel, Unknown.isForeign] at hNotF
        | string strVal =>
          iunfold unknownAt at HvalOut
          icases HvalOut with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists some strVal
          isplitr; · ipureintro; rfl
          isplitr; · iexact Hparams
          ipureintro; intro claimed; constructor
          · intro hSome
            injection hSome with hEq
            subst hEq
            refine ⟨metaEntries, hME, ?_⟩
            simp only [Unknown.get] at hFieldModel
            cases hL : metaEntries.lookup McpInboundClassification.Intent.protocolVersionMetaKey with
            | none => rw [hL] at hFieldModel; cases hFieldModel
            | some v => rw [hL] at hFieldModel; simp only [Option.getD_some] at hFieldModel; rw [hFieldModel]
          · intro ⟨me', hME', hLook'⟩
            have hEqME := hUnique me' hME'
            subst hEqME
            simp only [Unknown.get, hLook', Option.getD_some] at hFieldModel
            injection hFieldModel with hStrEq
            rw [hStrEq]
        | array _ =>
          iunfold unknownAt at HvalOut
          icases HvalOut with ⟨%arrLoc, %arrVals, %rfl, -, -⟩
          wp_pures; imodintro; iapply Hpost; ileft
          iexists none
          isplitr; · ipureintro; rfl
          isplitr; · iexact Hparams
          ipureintro; intro claimed; constructor <;> intro h
          · cases h
          · rcases h with ⟨me', hME', hLook'⟩
            have hEqME := hUnique me' hME'
            subst hEqME
            simp only [Unknown.get, hLook', Option.getD_some] at hFieldModel
            cases hFieldModel
        | object _ =>
          iunfold unknownAt at HvalOut
          icases HvalOut with ⟨%objLoc, %objVals, ⟨%rfl, -⟩, -, -⟩
          wp_pures; imodintro; iapply Hpost; ileft
          iexists none
          isplitr; · ipureintro; rfl
          isplitr; · iexact Hparams
          ipureintro; intro claimed; constructor <;> intro h
          · cases h
          · rcases h with ⟨me', hME', hLook'⟩
            have hEqME := hUnique me' hME'
            subst hEqME
            simp only [Unknown.get, hLook', Option.getD_some] at hFieldModel
            cases hFieldModel
        | «undefined» =>
          iunfold unknownAt at HvalOut
          icases HvalOut with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists none
          isplitr; · ipureintro; rfl
          isplitr; · iexact Hparams
          ipureintro; intro claimed; constructor <;> intro h
          · cases h
          · rcases h with ⟨me', hME', hLook'⟩
            have hEqME := hUnique me' hME'
            subst hEqME
            simp only [Unknown.get, hLook', Option.getD_some] at hFieldModel
            cases hFieldModel
        | «null» =>
          iunfold unknownAt at HvalOut
          icases HvalOut with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists none
          isplitr; · ipureintro; rfl
          isplitr; · iexact Hparams
          ipureintro; intro claimed; constructor <;> intro h
          · cases h
          · rcases h with ⟨me', hME', hLook'⟩
            have hEqME := hUnique me' hME'
            subst hEqME
            simp only [Unknown.get, hLook', Option.getD_some] at hFieldModel
            cases hFieldModel
        | bool _ =>
          iunfold unknownAt at HvalOut
          icases HvalOut with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists none
          isplitr; · ipureintro; rfl
          isplitr; · iexact Hparams
          ipureintro; intro claimed; constructor <;> intro h
          · cases h
          · rcases h with ⟨me', hME', hLook'⟩
            have hEqME := hUnique me' hME'
            subst hEqME
            simp only [Unknown.get, hLook', Option.getD_some] at hFieldModel
            cases hFieldModel
        | number _ =>
          iunfold unknownAt at HvalOut
          icases HvalOut with %rfl
          wp_pures; imodintro; iapply Hpost; ileft
          iexists none
          isplitr; · ipureintro; rfl
          isplitr; · iexact Hparams
          ipureintro; intro claimed; constructor <;> intro h
          · cases h
          · rcases h with ⟨me', hME', hLook'⟩
            have hEqME := hUnique me' hME'
            subst hEqME
            simp only [Unknown.get, hLook', Option.getD_some] at hFieldModel
            cases hFieldModel
      · cases hNone
  · exact False.elim hMetaThrows

end

end McpInboundClassification.src.shared.envelope
