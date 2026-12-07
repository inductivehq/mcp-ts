import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.classificationForClaim
import McpInboundClassification.Triple.src.shared.protocolEras.Triples.Defs
import McpInboundClassification.Spec.src.shared.protocolEras.isModernProtocolVersion

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

private theorem msg_cls_toPerm (p : Perm) {l : Loc} {era : List UInt16} {revision : Option (List UInt16)}
    {wRev : Val}
    (hValid : era = [0x6C, 0x65, 0x67, 0x61, 0x63, 0x79] ∨ era = [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E])
    (hRev : wRev = optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) revision) :
    objId (GF := GF) .exclusive l -∗
    (l .ₗ "era") ↦ some il_val(#(.str16 era)) -∗
    (l .ₗ "revision") ↦ some wRev -∗
    |==> src.types.types.MessageClassification.own (GF := GF) p il_val(#(.loc l)) ⟨era, revision⟩ := by
  iintro H0 H1 H2
  subst hRev
  unfold objId
  simp only [Perm.dfrac_exclusive]
  imod cell_toPerm p $$ H0 with H0
  imod cell_toPerm p $$ H1 with H1
  imod cell_toPerm p $$ H2 with H2
  iunfold src.types.types.MessageClassification.own
  iunfold objId
  imodintro
  iexists l
  isplitr; · ipureintro; rfl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitr; · ipureintro; exact hValid
  iexact H2

theorem classificationForClaim.wp_proof
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF)) :
    classificationForClaim.spec (GF := GF) := by
  intro permission claimedVersion
  iintro %post - Hpost
  cases claimedVersion with
  | none =>
    simp only [optionVal]
    wp_rec
    wp_pures
    wp_apply src.types.types.MessageClassification.wp_alloc $$ [] with %clsLoc ⟨Hid, Hera, Hrev⟩
    · itrivial
    wp_pures; wp_store; wp_store; wp_pures
    imod (msg_cls_toPerm permission (revision := none) (wRev := il_val(undefined)) (Or.inr rfl) rfl) $$ Hid Hera Hrev with Hown
    imodintro
    iapply Hpost
    isplitl [Hown]; · iexact Hown
    ipureintro; constructor
    · intro _; rfl
    · intro c hEq; cases hEq
  | some claimed =>
    simp only [optionVal]
    wp_rec
    wp_pures
    wp_apply src.types.types.MessageClassification.wp_alloc $$ [] with %clsLoc ⟨Hid, Hera, Hrev⟩
    · itrivial
    wp_pures
    wp_apply (wp_isModernProtocolVersion claimed) $$ [] with %isMod %hIsMod
    · ipureintro; trivial
    cases isMod with
    | true =>
      have hModProp : McpInboundClassification.Intent.IsModernProtocolVersion claimed := hIsMod.1 rfl
      wp_pures; wp_store; wp_store; wp_pures
      imod (msg_cls_toPerm permission (revision := some claimed) (wRev := il_val(#(.str16 claimed))) (Or.inr rfl) rfl) $$ Hid Hera Hrev with Hown
      imodintro
      iapply Hpost
      isplitl [Hown]; · iexact Hown
      ipureintro; constructor
      · intro hEq; cases hEq
      · intro c hEq; injection hEq with hC; subst hC
        exact ⟨fun _ => rfl, fun hNot => False.elim (hNot hModProp)⟩
    | false =>
      have hNotMod : ¬ McpInboundClassification.Intent.IsModernProtocolVersion claimed := by
        intro hM; have hT := hIsMod.2 hM; cases hT
      wp_pures; wp_store; wp_store; wp_pures
      imod (msg_cls_toPerm permission (revision := some claimed) (wRev := il_val(#(.str16 claimed))) (Or.inl rfl) rfl) $$ Hid Hera Hrev with Hown
      imodintro
      iapply Hpost
      isplitl [Hown]; · iexact Hown
      ipureintro; constructor
      · intro hEq; cases hEq
      · intro c hEq; injection hEq with hC; subst hC
        exact ⟨fun hMod => False.elim (hNotMod hMod), fun _ => rfl⟩

end

end McpInboundClassification.src.shared.inboundClassification
