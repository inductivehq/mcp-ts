import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.code
import McpInboundClassification.Spec.src.types.errors.ProtocolError.message
import McpInboundClassification.Spec.src.types.errors.ProtocolError.data

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in private theorem rej_toPerm (p : Perm) {l : Loc} {rung cell : List UInt16} {httpStatus code : Int}
    {message : List UInt16} {data : Unknown} {settled : Bool} {w₇ : Val}
    (hValid : InboundValidationRung.valid rung) :
    objId (GF := GF) .exclusive l -∗
    (l .ₗ "kind") ↦ some il_val(utf16("reject")) -∗
    (l .ₗ "rung") ↦ some il_val(#(.str16 rung)) -∗
    (l .ₗ "cell") ↦ some il_val(#(.str16 cell)) -∗
    (l .ₗ "httpStatus") ↦ some il_val(#(.int httpStatus)) -∗
    (l .ₗ "code") ↦ some il_val(#(.int code)) -∗
    (l .ₗ "message") ↦ some il_val(#(.str16 message)) -∗
    (l .ₗ "data") ↦ some w₇ -∗
    unknownAt (GF := GF) w₇ data -∗
    (l .ₗ "settled") ↦ some il_val(#(.bool settled)) -∗
    |==> InboundClassificationOutcome.own (GF := GF) p il_val(#(.loc l)) (.reject rung cell httpStatus code message data settled) := by
  iintro H0 H1 H2 H3 H4 H5 H6 H7 #S7 H8
  unfold objId
  simp only [Perm.dfrac_exclusive]
  imod cell_toPerm p $$ H0 with H0
  imod cell_toPerm p $$ H1 with H1
  imod cell_toPerm p $$ H2 with H2
  imod cell_toPerm p $$ H3 with H3
  imod cell_toPerm p $$ H4 with H4
  imod cell_toPerm p $$ H5 with H5
  imod cell_toPerm p $$ H6 with H6
  imod cell_toPerm p $$ H7 with H7
  imod cell_toPerm p $$ H8 with H8
  iunfold InboundClassificationOutcome.own
  iunfold objId
  imodintro
  iexists l
  isplitr; · ipureintro; rfl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitr; · ipureintro; exact hValid
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [H6]; · iexact H6
  isplitl [H7]
  · iexists w₇
    isplitl [H7]; · iexact H7
    iexact S7
  iexact H8

theorem rejection.wp_core :
    rejection.spec (GF := GF) := by
  intro boundary hContract permission rung cell httpStatus error settled
  have ⟨_, _, _, _, _, _, _, _, _, _, hProtoCode, hProtoMsg, hProtoData, _, _, _⟩ := hContract
  iintro %post ⟨%hRungValid, %hErrNotNull, %hErrNotUndef⟩ Hpost
  dsimp only at hErrNotNull hErrNotUndef
  wp_rec
  wp_pures
  wp_apply InboundClassificationOutcome.reject.wp_alloc $$ [] with %rejLoc ⟨Hid, Hkind, Hrung, Hcell, Hstatus, Hcode, Hmsg, Hdata, Hsettled⟩
  · itrivial
  wp_pures; wp_store; wp_store; wp_store; wp_store; wp_store; wp_pures
  wp_apply (wp_checkReference_value error (referenceTypeError (some "code") "get") hErrNotNull hErrNotUndef) $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hProtoCode error) $$ [] with %codeVal %hCodeEq
  · ipureintro; trivial
  wp_pures; wp_store; wp_pures
  wp_apply (wp_checkReference_value error (referenceTypeError (some "message") "get") hErrNotNull hErrNotUndef) $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hProtoMsg error) $$ [] with %msgVal %hMsgEq
  · ipureintro; trivial
  wp_pures; wp_store; wp_pures
  wp_apply (wp_checkReference_value error (referenceTypeError (some "data") "get") hErrNotNull hErrNotUndef) $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hProtoData error) $$ [] with %dataVal1 %dataModel1 ⟨#HdataAt1, %hDataEq1⟩
  · ipureintro; trivial
  dsimp only at hDataEq1
  wp_pures
  by_cases hUndef : dataVal1 = il_val(undefined)
  · rw [show (!decide (dataVal1 = il_val(undefined))) = false by simp [hUndef]]
    wp_pures; wp_store; wp_pures
    have hRW : ⊢ unknownAt (GF := GF) dataVal1 dataModel1 -∗ unknownAt (GF := GF) il_val(undefined) (boundary.errorData error) := by
      rw [← hDataEq1, ← hUndef]; iintro H; iexact H
    ihave HdataAtUndef := hRW $$ HdataAt1
    dsimp only at hCodeEq hMsgEq
    subst hCodeEq; subst hMsgEq
    imod (rej_toPerm permission hRungValid)
      $$ Hid Hkind Hrung Hcell Hstatus Hcode Hmsg Hdata HdataAtUndef Hsettled with Houtcome
    imodintro; iapply Hpost; ileft
    iexists il_val(#(.loc rejLoc)), (.reject rung cell httpStatus (boundary.errorCode error) (boundary.errorMessage error) (boundary.errorData error) settled)
    isplitr; · ipureintro; rfl
    isplitl [Houtcome]
    · iunfold InboundLadderRejection.own
      isplitl [Houtcome]
      · iexact Houtcome
      · ipureintro; rfl
    · ipureintro; rfl
  · rw [show (!decide (dataVal1 = il_val(undefined))) = true by simp [hUndef]]
    wp_pures
    wp_apply (wp_checkReference_value error (referenceTypeError (some "data") "get") hErrNotNull hErrNotUndef) $$ [] with -
    · itrivial
    wp_pures
    wp_apply (hProtoData error) $$ [] with %dataVal2 %dataModel2 ⟨#HdataAt2, %hDataEq2⟩
    · ipureintro; trivial
    dsimp only at hDataEq2
    wp_pures; wp_store; wp_store; wp_pures
    have hRW2 : ⊢ unknownAt (GF := GF) dataVal2 dataModel2 -∗ unknownAt (GF := GF) dataVal2 (boundary.errorData error) := by
      rw [← hDataEq2]; iintro H; iexact H
    ihave HdataAt2' := hRW2 $$ HdataAt2
    dsimp only at hCodeEq hMsgEq
    subst hCodeEq; subst hMsgEq
    imod (rej_toPerm permission hRungValid)
      $$ Hid Hkind Hrung Hcell Hstatus Hcode Hmsg Hdata HdataAt2' Hsettled with Houtcome
    imodintro; iapply Hpost; ileft
    iexists il_val(#(.loc rejLoc)), (.reject rung cell httpStatus (boundary.errorCode error) (boundary.errorMessage error) (boundary.errorData error) settled)
    isplitr; · ipureintro; rfl
    isplitl [Houtcome]
    · iunfold InboundLadderRejection.own
      isplitl [Houtcome]
      · iexact Houtcome
      · ipureintro; rfl
    · ipureintro; rfl

theorem rejection.wp_proof
    (_h_code : src.types.errors.ProtocolError.code.spec (GF := GF))
    (_h_message : src.types.errors.ProtocolError.message.spec (GF := GF))
    (_h_data : src.types.errors.ProtocolError.data.spec (GF := GF)) :
    rejection.spec (GF := GF) :=
  rejection.wp_core

end

end McpInboundClassification.src.shared.inboundClassification
