import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.stripHttpOws

namespace McpInboundClassification.src.shared.inboundClassification
open InductiveLean InductiveLean.TypeScript

private theorem ows_all_nil {xs l1 t1 l2 t2 : List UInt16}
    (hEq : l1 ++ xs ++ t1 = l2 ++ [] ++ t2)
    (hOws : ∀ u ∈ l2 ++ t2, u = 9 ∨ u = 32)
    (hHead : ∀ f, xs.head? = some f → f ≠ 9 ∧ f ≠ 32) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    exfalso
    have hMem : x ∈ l1 ++ (x :: rest) ++ t1 := by simp
    rw [hEq] at hMem
    simp only [List.append_nil] at hMem
    have hX := hOws x hMem
    have hF := hHead x rfl
    rcases hX with rfl | rfl <;> simp at hF

private theorem ows_leading_eq :
    ∀ {l1 l2 a b t1 t2 : List UInt16},
      l1 ++ a ++ t1 = l2 ++ b ++ t2 →
      a ≠ [] → b ≠ [] →
      (∀ u ∈ l1, u = 9 ∨ u = 32) →
      (∀ u ∈ l2, u = 9 ∨ u = 32) →
      (∀ f, a.head? = some f → f ≠ 9 ∧ f ≠ 32) →
      (∀ f, b.head? = some f → f ≠ 9 ∧ f ≠ 32) →
      l1 = l2
  | [], [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | [], y :: l2', a, _, _, _, hEq, haNe, _, _, hl2, haH, _ => by
    exfalso
    cases a with
    | nil => exact haNe rfl
    | cons a0 _ =>
      simp only [List.nil_append, List.cons_append] at hEq
      injection hEq with hY
      have h1 := hl2 y (by simp)
      have h2 := haH a0 rfl
      subst hY; rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> simp at h2
  | x :: l1', [], _, b, _, _, hEq, _, hbNe, hl1, _, _, hbH => by
    exfalso
    cases b with
    | nil => exact hbNe rfl
    | cons b0 _ =>
      simp only [List.nil_append, List.cons_append] at hEq
      injection hEq with hX
      have h1 := hl1 x (by simp)
      have h2 := hbH b0 rfl
      subst hX; rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> simp at h2
  | x :: l1', y :: l2', a, b, t1, t2, hEq, haNe, hbNe, hl1, hl2, haH, hbH => by
    simp only [List.cons_append] at hEq
    injection hEq with hXY hRest
    subst hXY
    congr 1
    exact ows_leading_eq hRest haNe hbNe
      (fun u hu => hl1 u (by simp [hu]))
      (fun u hu => hl2 u (by simp [hu]))
      haH hbH

private theorem ows_prefix_eq :
    ∀ {a b t1 t2 : List UInt16},
      a ++ t1 = b ++ t2 →
      (∀ u ∈ t1, u = 9 ∨ u = 32) →
      (∀ u ∈ t2, u = 9 ∨ u = 32) →
      (∀ l, a.getLast? = some l → l ≠ 9 ∧ l ≠ 32) →
      (∀ l, b.getLast? = some l → l ≠ 9 ∧ l ≠ 32) →
      a = b := by
  intro a b t1 t2 hEq ht1 ht2 haL hbL
  have hRev : t1.reverse ++ a.reverse = t2.reverse ++ b.reverse := by
    simpa [List.reverse_append] using congrArg List.reverse hEq
  have haRevHead : ∀ f, a.reverse.head? = some f → f ≠ 9 ∧ f ≠ 32 := by
    intro f hf
    rw [← List.getLast?_eq_head?_reverse] at hf
    exact haL f hf
  have hbRevHead : ∀ f, b.reverse.head? = some f → f ≠ 9 ∧ f ≠ 32 := by
    intro f hf
    rw [← List.getLast?_eq_head?_reverse] at hf
    exact hbL f hf
  by_cases haNil : a = []
  · subst haNil
    have : b.reverse = [] := ows_all_nil (xs := b.reverse) (l1 := t2.reverse) (t1 := [])
      (l2 := t1.reverse) (t2 := []) (by simpa using hRev.symm)
      (by intro u hu; simp only [List.append_nil, List.mem_reverse] at hu; exact ht1 u hu)
      hbRevHead
    have hbNil : b = [] := List.reverse_eq_nil_iff.1 this
    exact hbNil.symm
  · by_cases hbNil : b = []
    · subst hbNil
      have : a.reverse = [] := ows_all_nil (xs := a.reverse) (l1 := t1.reverse) (t1 := [])
        (l2 := t2.reverse) (t2 := []) (by simpa using hRev)
        (by intro u hu; simp only [List.append_nil, List.mem_reverse] at hu; exact ht2 u hu)
        haRevHead
      exact List.reverse_eq_nil_iff.1 this
    · have hTrRev : t1.reverse = t2.reverse := ows_leading_eq
        (l1 := t1.reverse) (l2 := t2.reverse) (a := a.reverse) (b := b.reverse) (t1 := []) (t2 := [])
        (by simpa using hRev)
        (by simp [haNil]) (by simp [hbNil])
        (by intro u hu; exact ht1 u (List.mem_reverse.1 hu))
        (by intro u hu; exact ht2 u (List.mem_reverse.1 hu))
        haRevHead hbRevHead
      rw [hTrRev] at hRev
      have hARev : a.reverse = b.reverse := List.append_cancel_left hRev
      exact List.reverse_inj.1 hARev

theorem OwsTrimmed.unique {raw a b : List UInt16}
    (ha : McpInboundClassification.Intent.OwsTrimmed raw a)
    (hb : McpInboundClassification.Intent.OwsTrimmed raw b) :
    a = b := by
  rcases ha with ⟨l1, t1, hEq1, hOws1, haH, haL⟩
  rcases hb with ⟨l2, t2, hEq2, hOws2, hbH, hbL⟩
  have hEq : l1 ++ a ++ t1 = l2 ++ b ++ t2 := hEq1.symm.trans hEq2
  by_cases haNil : a = []
  · subst haNil
    have hbNil := ows_all_nil hEq.symm
      (fun u hu => hOws1 u hu) hbH
    exact hbNil.symm
  · by_cases hbNil : b = []
    · subst hbNil
      exact ows_all_nil hEq (fun u hu => hOws2 u hu) haH
    · have hLead : l1 = l2 := ows_leading_eq hEq haNil hbNil
        (fun u hu => hOws1 u (List.mem_append_left _ hu))
        (fun u hu => hOws2 u (List.mem_append_left _ hu))
        haH hbH
      subst hLead
      simp only [List.append_assoc] at hEq
      have hAT : a ++ t1 = b ++ t2 := List.append_cancel_left hEq
      exact ows_prefix_eq hAT
        (fun u hu => hOws1 u (List.mem_append_right _ hu))
        (fun u hu => hOws2 u (List.mem_append_right _ hu))
        haL hbL

private theorem utf16CodePointAt_of_idx (s : List UInt16) (i : Nat) (hi : i < s.length) :
    ∃ code : Int, utf16CodePointAt s (i : Int) = some code ∧
      ((code = 9 ∨ code = 32) ↔ (s[i] = 9 ∨ s[i] = 32)) := by
  unfold utf16CodePointAt
  have hCond : ¬ ((i : Int) < 0 ∨ (s.length : Int) ≤ (i : Int)) := by omega
  simp only [hCond, ↓reduceDIte, Int.toNat_natCast]
  by_cases h1 : 55296 ≤ s[i].toNat ∧ s[i].toNat ≤ 56319 ∧ i + 1 < s.length
  · simp only [h1]
    by_cases h2 : 56320 ≤ s[i + 1].toNat ∧ s[i + 1].toNat ≤ 57343
    · simp only [h2]
      refine ⟨(((s[i].toNat - 55296) * 1024 + (s[i + 1].toNat - 56320) + 65536 : Nat) : Int), rfl, ?_⟩
      constructor <;> intro h
      · omega
      · exfalso; rcases h with hEq | hEq <;> rw [hEq] at h1 <;> simp at h1
    · simp only [h2]
      refine ⟨(s[i].toNat : Int), rfl, ?_⟩
      constructor <;> intro h
      · rcases h with hEq | hEq
        · left; exact UInt16.toNat_inj.1 (Int.ofNat.inj hEq)
        · right; exact UInt16.toNat_inj.1 (Int.ofNat.inj hEq)
      · rcases h with hEq | hEq <;> simp [hEq]
  · simp only [h1]
    refine ⟨(s[i].toNat : Int), rfl, ?_⟩
    constructor <;> intro h
    · rcases h with hEq | hEq
      · left; exact UInt16.toNat_inj.1 (Int.ofNat.inj hEq)
      · right; exact UInt16.toNat_inj.1 (Int.ofNat.inj hEq)
    · rcases h with hEq | hEq <;> simp [hEq]

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem stripHttpOws.wp_proof :
    stripHttpOws.spec (GF := GF) := by
  intro value
  iintro %post - Hpost
  wp_rec
  wp_pures
  wp_alloc startLoc with Hstart
  wp_pures
  let loopInv1 : IProp GF := iprop(∃ s : Nat, startLoc ↦ some il_val(#(.int s)) ∗
    ⌜s ≤ value.length ∧ ∀ i, i < s → value[i]? = some (9 : UInt16) ∨ value[i]? = some (32 : UInt16)⌝)
  let whenTrue1 : IProp GF := iprop(∃ s : Nat, startLoc ↦ some il_val(#(.int s)) ∗
    ⌜s < value.length ∧ ∀ i, i < s → value[i]? = some (9 : UInt16) ∨ value[i]? = some (32 : UInt16)⌝)
  let whenFalse1 : IProp GF := iprop(∃ s : Nat, startLoc ↦ some il_val(#(.int s)) ∗
    ⌜s ≤ value.length ∧ (∀ i, i < s → value[i]? = some (9 : UInt16) ∨ value[i]? = some (32 : UInt16)) ∧
      (∀ hs : s < value.length, value[s] ≠ 9 ∧ value[s] ≠ 32)⌝)
  wp_apply (wp_forThrows _ _ _ loopInv1 whenTrue1 whenFalse1 (fun _ => iprop(False))) $$ [Hstart] with %loop1Out Hloop1Out
  · iintro %cPost ⟨%s, HsCell, %hsLen, %hsAll⟩ HcPost
    wp_pures; wp_load; wp_pures
    wp_apply (wp_checkReference_value il_val(#(.str16 value)) _ (by simp) (by simp)) $$ [] with -; · itrivial
    wp_pures
    by_cases hsLt : s < value.length
    · rw [show decide ((s : Int) < (value.length : Int)) = true by simp; omega]
      imodintro; iapply HcPost; ileft
      iexists true; isplitr; · ipureintro; rfl
      simp only [↓reduceIte]; iexists s; iframe HsCell; ipureintro; exact ⟨hsLt, hsAll⟩
    · rw [show decide ((s : Int) < (value.length : Int)) = false by simp [decide_eq_false_iff_not]; omega]
      imodintro; iapply HcPost; ileft
      iexists false; isplitr; · ipureintro; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]; iexists s; iframe HsCell; ipureintro; exact ⟨hsLen, hsAll, fun hs => False.elim (hsLt hs)⟩
  · iintro %bPost ⟨%s, HsCell, %hsLt, %hsAll⟩ HbPost
    wp_pures
    wp_apply (wp_checkReference_value il_val(#(.str16 value)) _ (by simp) (by simp)) $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply (wp_strCodePointAt value s) $$ [] with -; · itrivial
    obtain ⟨code, hCodeEq, hCodeOws⟩ := utf16CodePointAt_of_idx value s hsLt
    rw [hCodeEq]
    simp only [optionVal]
    wp_pures
    by_cases hIsOws : value[s] = 9 ∨ value[s] = 32
    · have hCode9or32 : code = 9 ∨ code = 32 := hCodeOws.2 hIsOws
      rcases hCode9or32 with rfl | rfl
      · wp_pures; wp_load; wp_pures; wp_store
        imodintro; iapply HbPost; unfold forThrowsPostcondition
        ileft
        isplitr
        · ipureintro; exact Or.inl rfl
        wp_pures; imodintro; ileft; iexists il_val(#())
        isplitr
        · ipureintro; rfl
        rw [show ((s : Int) + 1) = (((s + 1 : Nat) : Int)) by omega] at *
        iexists (s + 1); iframe HsCell
        ipureintro; refine ⟨by omega, fun i hi => ?_⟩
        by_cases hiLt : i < s
        · exact hsAll i hiLt
        · have hiEq : i = s := by omega
          subst hiEq; simpa [List.getElem?_eq_getElem hsLt] using hIsOws
      · wp_pures; wp_load; wp_pures; wp_store
        imodintro; iapply HbPost; unfold forThrowsPostcondition
        ileft
        isplitr
        · ipureintro; exact Or.inl rfl
        wp_pures; imodintro; ileft; iexists il_val(#())
        isplitr
        · ipureintro; rfl
        rw [show ((s : Int) + 1) = (((s + 1 : Nat) : Int)) by omega] at *
        iexists (s + 1); iframe HsCell
        ipureintro; refine ⟨by omega, fun i hi => ?_⟩
        by_cases hiLt : i < s
        · exact hsAll i hiLt
        · have hiEq : i = s := by omega
          subst hiEq; simpa [List.getElem?_eq_getElem hsLt] using hIsOws
    · have hNot9 : code ≠ 9 := fun h => hIsOws (hCodeOws.1 (Or.inl h))
      have hNot32 : code ≠ 32 := fun h => hIsOws (hCodeOws.1 (Or.inr h))
      rw [show (!decide (code = 9)) = true by simp [hNot9]]
      wp_pures
      rw [show (!decide (code = 32)) = true by simp [hNot32]]
      wp_pures
      iapply HbPost; unfold forThrowsPostcondition
      iright; ileft; isplitr; · ipureintro; rfl
      iexists s; iframe HsCell; ipureintro
      refine ⟨by omega, hsAll, fun _ => ⟨fun h => hIsOws (Or.inl h), fun h => hIsOws (Or.inr h)⟩⟩
  · iexists 0; iframe Hstart; ipureintro; refine ⟨Nat.zero_le _, fun i hi => by omega⟩
  icases Hloop1Out with (⟨%rfl, %startIdx, HsCell, %hsLen, %hsAll, %hsNotOws⟩ | ⟨%retVal, %rfl, hFalse⟩)
  · wp_pures
    wp_apply (wp_checkReference_value il_val(#(.str16 value)) _ (by simp) (by simp)) $$ [] with -; · itrivial
    wp_pures
    wp_alloc endLoc with Hend
    wp_pures
    let loopInv2 : IProp GF := iprop(∃ e : Nat, endLoc ↦ some il_val(#(.int e)) ∗
      startLoc ↦ some il_val(#(.int startIdx)) ∗
      ⌜startIdx ≤ e ∧ e ≤ value.length ∧
        ∀ j (hj1 : e ≤ j) (hj2 : j < value.length), value[j]'hj2 = 9 ∨ value[j]'hj2 = 32⌝)
    let whenTrue2 : IProp GF := iprop(∃ e : Nat, endLoc ↦ some il_val(#(.int e)) ∗
      startLoc ↦ some il_val(#(.int startIdx)) ∗
      ⌜startIdx < e ∧ e ≤ value.length ∧
        ∀ j (hj1 : e ≤ j) (hj2 : j < value.length), value[j]'hj2 = 9 ∨ value[j]'hj2 = 32⌝)
    let whenFalse2 : IProp GF := iprop(∃ e : Nat, endLoc ↦ some il_val(#(.int e)) ∗
      startLoc ↦ some il_val(#(.int startIdx)) ∗
      ⌜startIdx ≤ e ∧ e ≤ value.length ∧
        (∀ j (hj1 : e ≤ j) (hj2 : j < value.length), value[j]'hj2 = 9 ∨ value[j]'hj2 = 32) ∧
        (∀ hGt : startIdx < e, value[e - 1]? ≠ some (9 : UInt16) ∧ value[e - 1]? ≠ some (32 : UInt16))⌝)
    wp_apply (wp_for _ _ _ loopInv2 whenTrue2 whenFalse2 (fun _ => iprop(False))) $$ [Hend HsCell] with %loop2Out Hloop2Out
    · iintro %cPost ⟨%e, HeCell, HsCell', %hse, %heLen, %heAll⟩ HcPost
      wp_pures; wp_load; wp_load; wp_pures
      by_cases hGt : startIdx < e
      · rw [show (!decide ((e : Int) ≤ (startIdx : Int))) = true by simp; omega]
        imodintro; iapply HcPost; simp only [↓reduceIte]
        iexists e; iframe HeCell HsCell'; ipureintro; exact ⟨hGt, heLen, heAll⟩
      · rw [show (!decide ((e : Int) ≤ (startIdx : Int))) = false by simp; omega]
        imodintro; iapply HcPost; simp only [Bool.false_eq_true, ↓reduceIte]
        iexists e; iframe HeCell HsCell'; ipureintro; exact ⟨hse, heLen, heAll, fun h => False.elim (hGt h)⟩
    · iintro %bPost ⟨%e, HeCell, HsCell', %hGt, %heLen, %heAll⟩ HbPost
      wp_pures
      wp_apply (wp_checkReference_value il_val(#(.str16 value)) _ (by simp) (by simp)) $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      wp_apply (wp_strCodePointAt value ((e : Int) - 1)) $$ [] with -; · itrivial
      rw [show ((e : Int) - 1) = (((e - 1 : Nat) : Int)) by omega]
      obtain ⟨code, hCodeEq, hCodeOws⟩ := utf16CodePointAt_of_idx value (e - 1) (by omega)
      rw [hCodeEq]
      simp only [optionVal]
      wp_pures
      by_cases hIsOws : value[e - 1]'(by omega) = 9 ∨ value[e - 1]'(by omega) = 32
      · have hCode9or32 : code = 9 ∨ code = 32 := hCodeOws.2 hIsOws
        rcases hCode9or32 with rfl | rfl
        · wp_pures; wp_load; wp_pures; wp_store
          imodintro; iapply HbPost; iapply wp_for_post_do
          wp_pures; imodintro
          rw [show ((e : Int) - 1) = (((e - 1 : Nat) : Int)) by omega] at *
          iexists (e - 1); iframe HeCell HsCell'
          ipureintro; refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
          by_cases hjEq : j = e - 1
          · subst hjEq; exact hIsOws
          · exact heAll j (by omega) hj2
        · wp_pures; wp_load; wp_pures; wp_store
          imodintro; iapply HbPost; iapply wp_for_post_do
          wp_pures; imodintro
          rw [show ((e : Int) - 1) = (((e - 1 : Nat) : Int)) by omega] at *
          iexists (e - 1); iframe HeCell HsCell'
          ipureintro; refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
          by_cases hjEq : j = e - 1
          · subst hjEq; exact hIsOws
          · exact heAll j (by omega) hj2
      · have hNot9 : code ≠ 9 := fun h => hIsOws (hCodeOws.1 (Or.inl h))
        have hNot32 : code ≠ 32 := fun h => hIsOws (hCodeOws.1 (Or.inr h))
        rw [show (!decide (code = 9)) = true by simp [hNot9]]
        wp_pures
        rw [show (!decide (code = 32)) = true by simp [hNot32]]
        wp_pures
        imodintro; iapply HbPost; iapply wp_for_post_break
        iexists e; iframe HeCell HsCell'; ipureintro
        exact ⟨by omega, heLen, heAll, fun _ => by simp only [List.getElem?_eq_getElem (by omega : e - 1 < value.length)]; exact ⟨fun h9 => hIsOws (Or.inl (Option.some.inj h9)), fun h32 => hIsOws (Or.inr (Option.some.inj h32))⟩⟩
    · iexists value.length; iframe Hend HsCell
      ipureintro; exact ⟨hsLen, Nat.le_refl _, fun j hj1 hj2 => by omega⟩
    icases Hloop2Out with (⟨%rfl, %endIdx, HeCell, HsCell', %hse, %heLen, %heAll, %heNotOws⟩ | ⟨%retVal2, %rfl, hFalse2⟩)
    · wp_pures; wp_load; wp_pures
      by_cases hZero : startIdx = 0
      · subst hZero
        rw [show decide (((0 : Nat) : Int) = 0) = true by decide]
        wp_pures; wp_load; wp_pures
        wp_apply (wp_checkReference_value il_val(#(.str16 value)) _ (by simp) (by simp)) $$ [] with -; · itrivial
        wp_pures
        by_cases hFull : endIdx = value.length
        · subst hFull
          rw [show decide ((value.length : Int) = (value.length : Int)) = true by simp]
          wp_pures; imodintro; iapply Hpost; ileft
          iexists value
          isplitr; · ipureintro; rfl
          ipureintro
          refine ⟨[], [], by simp, by simp, ?_, ?_⟩
          · intro f hf
            have hPos : 0 < value.length := by cases value with | nil => cases hf | cons _ _ => simp
            have hEqF : value[0] = f := by cases value with | nil => cases hf | cons _ _ => cases hf; rfl
            rw [← hEqF]
            exact hsNotOws hPos
          · intro l hl
            have hPos : 0 < value.length := by cases value with | nil => cases hl | cons _ _ => simp
            have hEqL : value[value.length - 1]'(by omega) = l := by
              rw [List.getLast?_eq_getElem?] at hl
              have hSome : value[value.length - 1]? = some (value[value.length - 1]'(by omega)) :=
                List.getElem?_eq_getElem (by omega)
              rw [hl] at hSome; cases hSome; rfl
            rw [← hEqL]
            have hN := heNotOws hPos
            rw [List.getElem?_eq_getElem (by omega : value.length - 1 < value.length)] at hN
            simpa using hN
        · rw [show decide ((endIdx : Int) = (value.length : Int)) = false by simp [decide_eq_false_iff_not]; omega]
          wp_pures
          wp_apply (wp_checkReference_value il_val(#(.str16 value)) _ (by simp) (by simp)) $$ [] with -; · itrivial
          wp_pures; wp_load; wp_load; wp_pures
          wp_apply (wp_strSlice value 0 endIdx) $$ [] with -; · itrivial
          wp_pures; imodintro; iapply Hpost; ileft
          iexists (utf16Slice value 0 endIdx)
          isplitr; · ipureintro; rfl
          ipureintro
          have hSliceEq : utf16Slice value 0 endIdx = value.take endIdx := by
            simp [utf16Slice, resolveSliceBound, show ¬ ((endIdx : Int) < 0) by omega]
          rw [hSliceEq]
          refine ⟨[], value.drop endIdx, ?_, ?_, ?_, ?_⟩
          · simp [List.take_append_drop]
          · intro u hu; simp only [List.nil_append] at hu
            rw [List.mem_iff_getElem] at hu
            rcases hu with ⟨k, hk, rfl⟩
            simp only [List.getElem_drop]
            exact heAll (endIdx + k) (by omega) (by rw [List.length_drop] at hk; omega)
          · intro f hf
            have hPos : 0 < endIdx := by
              cases hTk : value.take endIdx with
              | nil =>
                rw [hTk] at hf; cases hf
              | cons _ _ =>
                have : 0 < (value.take endIdx).length := by rw [hTk]; simp
                rw [List.length_take] at this; omega
            have hEqF : value[0]'(by omega) = f := by
              have hHead : (value.take endIdx)[0]? = some f := by rw [← List.head?_eq_getElem?]; exact hf
              rw [List.getElem?_take_of_lt hPos, List.getElem?_eq_getElem (by omega)] at hHead
              cases hHead; rfl
            rw [← hEqF]
            exact hsNotOws (by omega)
          · intro l hl
            have hPos : 0 < endIdx := by
              cases hTk : value.take endIdx with
              | nil => rw [hTk] at hl; cases hl
              | cons _ _ =>
                have : 0 < (value.take endIdx).length := by rw [hTk]; simp
                rw [List.length_take] at this; omega
            have hEqL : value[endIdx - 1]'(by omega) = l := by
              rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left heLen] at hl
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hl
              cases hl; rfl
            rw [← hEqL]
            have hN := heNotOws hPos
            rw [List.getElem?_eq_getElem (by omega : endIdx - 1 < value.length)] at hN
            simpa using hN
      · rw [show decide ((startIdx : Int) = 0) = false by simp [decide_eq_false_iff_not]; omega]
        wp_pures
        wp_apply (wp_checkReference_value il_val(#(.str16 value)) _ (by simp) (by simp)) $$ [] with -; · itrivial
        wp_pures; wp_load; wp_load; wp_pures
        wp_apply (wp_strSlice value startIdx endIdx) $$ [] with -; · itrivial
        wp_pures; imodintro; iapply Hpost; ileft
        iexists (utf16Slice value startIdx endIdx)
        isplitr; · ipureintro; rfl
        ipureintro
        have hSliceEq : utf16Slice value startIdx endIdx = (value.take endIdx).drop startIdx := by
          simp only [utf16Slice, resolveSliceBound, show ¬ ((startIdx : Int) < 0) by omega,
            show ¬ ((endIdx : Int) < 0) by omega, ↓reduceIte, Int.toNat_natCast,
            Nat.min_eq_left (by omega : startIdx ≤ value.length),
            Nat.min_eq_left (by omega : endIdx ≤ value.length)]
        rw [hSliceEq]
        refine ⟨value.take startIdx, value.drop endIdx, ?_, ?_, ?_, ?_⟩
        · have hTk : value.take startIdx ++ (value.take endIdx).drop startIdx = value.take endIdx := by
            have := List.take_append_drop startIdx (value.take endIdx)
            rw [List.take_take, Nat.min_eq_left hse] at this
            exact this
          rw [hTk, List.take_append_drop]
        · intro u hu
          rcases List.mem_append.1 hu with hL | hR
          · rw [List.mem_iff_getElem] at hL
            rcases hL with ⟨i, hi, rfl⟩
            simp only [List.getElem_take]
            rw [List.length_take] at hi
            simpa [List.getElem?_eq_getElem (by omega : i < value.length)] using hsAll i (by omega)
          · rw [List.mem_iff_getElem] at hR
            rcases hR with ⟨k, hk, rfl⟩
            simp only [List.getElem_drop]
            rw [List.length_drop] at hk
            exact heAll (endIdx + k) (by omega) (by omega)
        · intro f hf
          have hGt : startIdx < endIdx := Nat.lt_of_not_ge (fun hLe => by
            have hEmpty : (value.take endIdx).drop startIdx = [] := by
              rw [List.drop_eq_nil_iff, List.length_take]; omega
            rw [hEmpty] at hf; cases hf)
          have hEqF : value[startIdx]'(by omega) = f := by
            have hH : ((value.take endIdx).drop startIdx)[0]? = some f := by
              rw [← List.head?_eq_getElem?]; exact hf
            rw [List.getElem?_drop, Nat.add_zero, List.getElem?_take_of_lt hGt,
              List.getElem?_eq_getElem (by omega)] at hH
            cases hH; rfl
          rw [← hEqF]
          exact hsNotOws (by omega)
        · intro l hl
          have hGt : startIdx < endIdx := Nat.lt_of_not_ge (fun hLe => by
            have hEmpty : (value.take endIdx).drop startIdx = [] := by
              rw [List.drop_eq_nil_iff, List.length_take]; omega
            rw [hEmpty] at hl; cases hl)
          have hEqL : value[endIdx - 1]'(by omega) = l := by
            rw [List.getLast?_eq_getElem?, List.length_drop, List.length_take,
              Nat.min_eq_left heLen, List.getElem?_drop,
              show startIdx + (endIdx - startIdx - 1) = endIdx - 1 by omega,
              List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hl
            cases hl; rfl
          rw [← hEqL]
          have hN := heNotOws hGt; simp only [List.getElem?_eq_getElem (by omega : endIdx - 1 < value.length), Option.some.injEq, ne_eq] at hN; exact hN
    · iexfalso; iexact hFalse2
  · iexfalso; iexact hFalse

end

end McpInboundClassification.src.shared.inboundClassification
