import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Spec.src.shared.envelope.requestMetaOf
import McpInboundClassification.Triple.core.constants.Triples.Defs
import McpInboundClassification.Spec.core.constants.PROTOCOL_VERSION_META_KEY

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem hasEnvelopeClaim.wp_proof
    (wp_requestMetaOf : requestMetaOf.spec (GF := GF))
    (wp_PROTOCOL_VERSION_META_KEY : core.constants.PROTOCOL_VERSION_META_KEY.spec (GF := GF)) :
    hasEnvelopeClaim.spec (GF := GF) := by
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
      iexists false
      isplitr; · ipureintro; rfl
      isplitr; · iexact Hparams
      ipureintro; constructor
      · intro h; cases h
      · intro ⟨metaEntries, hME, _⟩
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
        wp_apply (wp_unknownIn_object (v := il_val(#(.loc metaLoc))) (es := metaEntries)
            (k := [0x69, 0x6F, 0x2E, 0x6D, 0x6F, 0x64, 0x65, 0x6C, 0x63, 0x6F, 0x6E, 0x74, 0x65, 0x78, 0x74, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]) (mode := -1))
            $$ [] with -
        · iexact HmetaCopy
        wp_pures; imodintro; iapply Hpost; ileft
        have hNotProto : ([0x69, 0x6F, 0x2E, 0x6D, 0x6F, 0x64, 0x65, 0x6C, 0x63, 0x6F, 0x6E, 0x74, 0x65, 0x78, 0x74, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E] : List UInt16) ∉ objectPrototypeKeys := by decide
        have hDecFalse : decide ([0x69, 0x6F, 0x2E, 0x6D, 0x6F, 0x64, 0x65, 0x6C, 0x63, 0x6F, 0x6E, 0x74, 0x65, 0x78, 0x74, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E] ∈ objectPrototypeKeys) = false :=
          decide_eq_false hNotProto
        have hKeyEq : McpInboundClassification.Intent.protocolVersionMetaKey = [0x69, 0x6F, 0x2E, 0x6D, 0x6F, 0x64, 0x65, 0x6C, 0x63, 0x6F, 0x6E, 0x74, 0x65, 0x78, 0x74, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E] := by decide
        iexists (metaEntries.lookup McpInboundClassification.Intent.protocolVersionMetaKey).isSome
        isplitr
        · ipureintro; simp only [hDecFalse, Bool.or_false, hKeyEq]
        isplitr; · iexact Hparams
        ipureintro; constructor
        · intro hSome; exact ⟨metaEntries, hME, hSome⟩
        · intro ⟨me', hME', hSome'⟩
          rcases hME with ⟨pe, hPE, hLook⟩
          rcases hME' with ⟨pe', hPE', hLook'⟩
          dsimp only at hPE hPE'
          rw [hPE] at hPE'
          injection hPE' with hEqPE
          subst hEqPE
          rw [hLook] at hLook'
          injection hLook' with hEqObj
          injection hEqObj with hEqME
          subst hEqME
          exact hSome'
      · cases hNone
  · exact False.elim hMetaThrows

end

end McpInboundClassification.src.shared.envelope
