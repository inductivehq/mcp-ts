import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Proof.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Spec.src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE
import McpInboundClassification.Proof.src.shared.inboundClassification.HEADER_MISMATCH_ERROR_CODE

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

private theorem crossCheckMismatch_body
    (boundary : McpInboundClassification.Intent.InboundBoundary)
    (hContract : McpInboundClassification.Intent.InboundContract (GF := GF) boundary)
    (permission : Perm) (cell header body rungStr : List UInt16)
    (hRungValid : InboundValidationRung.valid rungStr) :
    {{ True }}
      il(v(&exceptionDoThrows)
        ((v(λ r₅, match r₅ with | injl(t₅) => injr(injl(injl(t₅))) | injr(e) => injr(injl(injr(e)))))
          ((v(λ t₄, v(&rejection) #(.str16 rungStr) #(.str16 cell) #400 t₄ #true))
            ((v(λ t₁,
                let t₂ := utf16("Bad Request: the request headers and body disagree: ") ++ #(.str16 body);
                let t₃ := ref((#(), injr(((utf16("mismatch"), ref((#(), injr(((utf16("header"), #(.str16 header)), injr(((utf16("body"), #(.str16 body)), injl(#())))))))), injl(#())))));
                v(&src.types.errors.ProtocolError.new) t₁ t₂ t₃))
              (v(&HEADER_MISMATCH_ERROR_CODE) #())))))
    {{ (res₁ : Val), RET res₁;
       ((∃ ret₁ retM₁, ⌜res₁ = il_val(injl(&ret₁))⌝ ∗
         InboundLadderRejection.own (GF := GF) permission ret₁ retM₁ ∗
         ⌜McpInboundClassification.Intent.RejectsWith retM₁ 400 (-32020)⌝) ∨
        (∃ thrown : Val, ⌜res₁ = il_val(injr(&thrown))⌝ ∗ ⌜False⌝)) }} := by
  have ⟨_, _, _, _, _, _, _, _, hProtoNew, _, _, _, _, _, _, _⟩ := hContract
  iintro %post - Hpost
  wp_apply HEADER_MISMATCH_ERROR_CODE.wp_proof $$ [] with %codeVal ⟨%hCodeVal, -⟩
  · ipureintro; trivial
  subst hCodeVal
  wp_pures
  wp_alloc innerLoc with HinnerCell
  wp_pures
  wp_alloc outerLoc with HouterCell
  wp_pures
  have hInnerList : ⊢ unknownList (GF := GF) [il_val(#(.str16 header)), il_val(#(.str16 body))] [.string header, .string body] := by
    unfold unknownList
    isplitl []
    · iunfold unknownAt; ipureintro; rfl
    unfold unknownList
    isplitl []
    · iunfold unknownAt; ipureintro; rfl
    unfold unknownList; itrivial
  ihave HinnerList := hInnerList
  have hInnerIntro := unknownAt_object_intro (GF := GF) (cell := innerLoc)
    (entries := [([0x68, 0x65, 0x61, 0x64, 0x65, 0x72], .string header), ([0x62, 0x6F, 0x64, 0x79], .string body)])
    (values := [il_val(#(.str16 header)), il_val(#(.str16 body))]) (by simp)
  simp only [Unknown.entryVals, listVal, List.map] at hInnerIntro
  imod hInnerIntro $$ HinnerCell HinnerList with #HinnerUnk
  have hOuterList : unknownAt (GF := GF) il_val(#(.loc innerLoc))
        (.object [([0x68, 0x65, 0x61, 0x64, 0x65, 0x72], .string header), ([0x62, 0x6F, 0x64, 0x79], .string body)]) ⊢
      unknownList (GF := GF) [il_val(#(.loc innerLoc))]
        [.object [([0x68, 0x65, 0x61, 0x64, 0x65, 0x72], .string header), ([0x62, 0x6F, 0x64, 0x79], .string body)]] := by
    iintro H
    unfold unknownList
    isplitl [H]
    · iexact H
    unfold unknownList; itrivial
  ihave HouterList := hOuterList $$ HinnerUnk
  have hOuterIntro := unknownAt_object_intro (GF := GF) (cell := outerLoc)
    (entries := [([0x6D, 0x69, 0x73, 0x6D, 0x61, 0x74, 0x63, 0x68],
      .object [([0x68, 0x65, 0x61, 0x64, 0x65, 0x72], .string header), ([0x62, 0x6F, 0x64, 0x79], .string body)])])
    (values := [il_val(#(.loc innerLoc))]) (by simp)
  simp only [Unknown.entryVals, listVal, List.map] at hOuterIntro
  imod hOuterIntro $$ HouterCell HouterList with #HouterUnk
  wp_apply (hProtoNew (-32020) _ il_val(#(.loc outerLoc)) _) $$ [] with %errVal ⟨-, %hErrCode, %hErrMsg, %hErrData, %hErrNotNull, %hErrNotUndef⟩
  · isplitl []
    · iexact HouterUnk
    · ipureintro; trivial
  wp_pures
  wp_apply (rejection.wp_core boundary hContract permission rungStr cell 400 errVal true)
      $$ [] with %rejOut HrejOut
  · ipureintro; exact ⟨hRungValid, hErrNotNull, hErrNotUndef⟩
  icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
  · wp_pures; imodintro; iapply Hpost; ileft
    iexists rejVal, rejModel
    isplitr; · ipureintro; rfl
    iframe HrejOwn
    ipureintro
    dsimp only [rejection.ensures] at hRejEns
    dsimp only at hErrCode
    rw [hRejEns, hErrCode]
    exact ⟨_, cell, _, _, true, rfl⟩
  · exact False.elim hRejThrows

theorem crossCheckMismatch.wp_core :
    crossCheckMismatch.spec (GF := GF) := by
  intro boundary hContract permission cell header body rung
  iintro %post ⟨%hRungValid, -⟩ Hpost
  cases rung with
  | none =>
    simp only [optionVal]
    wp_rec
    wp_pures
    have hDefRung : InboundValidationRung.valid [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E] := by
      unfold InboundValidationRung.valid; simp
    wp_apply (crossCheckMismatch_body boundary hContract permission cell header body
      [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E] hDefRung)
      $$ [] with %res₁ Hres₁
    · itrivial
    iapply Hpost
    icases Hres₁ with (⟨%ret₁, %retM₁, %hRes, Hown, %hEns⟩ | ⟨%thrown, %hRes, %hThrows⟩)
    · ileft; iexists ret₁, retM₁
      isplitr
      · ipureintro; exact hRes
      isplitl [Hown]
      · iexact Hown
      · ipureintro; exact hEns
    · exact False.elim hThrows
  | some rungStr =>
    simp only [optionVal]
    wp_rec
    wp_pures
    have hRungSome := hRungValid rungStr rfl
    wp_apply (crossCheckMismatch_body boundary hContract permission cell header body rungStr hRungSome)
      $$ [] with %res₁ Hres₁
    · itrivial
    iapply Hpost
    icases Hres₁ with (⟨%ret₁, %retM₁, %hRes, Hown, %hEns⟩ | ⟨%thrown, %hRes, %hThrows⟩)
    · ileft; iexists ret₁, retM₁
      isplitr
      · ipureintro; exact hRes
      isplitl [Hown]
      · iexact Hown
      · ipureintro; exact hEns
    · exact False.elim hThrows

theorem crossCheckMismatch.wp_proof
    (_wp_rejection : rejection.spec (GF := GF))
    (_h_new : src.types.errors.ProtocolError.new.spec (GF := GF))
    (_wp_HEADER_MISMATCH_ERROR_CODE : HEADER_MISMATCH_ERROR_CODE.spec (GF := GF)) :
    crossCheckMismatch.spec (GF := GF) :=
  crossCheckMismatch.wp_core

end

end McpInboundClassification.src.shared.inboundClassification
