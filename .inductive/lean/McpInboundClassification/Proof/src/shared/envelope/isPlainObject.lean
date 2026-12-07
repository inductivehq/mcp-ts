import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.isPlainObject
import McpInboundClassification.Spec.Intent.Boundaries

namespace McpInboundClassification.src.shared.envelope

open InductiveLean InductiveLean.TypeScript

theorem UnknownNoForeign.not_foreign {value : Unknown} (hNo : McpInboundClassification.Intent.UnknownNoForeign value) :
    value.isForeign = false := by
  cases value with
  | foreign _ => exact False.elim hNo
  | _ => rfl

theorem UnknownNoForeign.entries_lookup {entries : List (List UInt16 × Unknown)} {key : List UInt16} {val : Unknown}
    (hNo : McpInboundClassification.Intent.UnknownNoForeignEntries entries)
    (hLookup : entries.lookup key = some val) :
    McpInboundClassification.Intent.UnknownNoForeign val := by
  induction entries with
  | nil => simp [List.lookup] at hLookup
  | cons head tail ih =>
    rcases head with ⟨entryKey, entryVal⟩
    simp only [McpInboundClassification.Intent.UnknownNoForeignEntries] at hNo
    simp only [List.lookup] at hLookup
    cases hEq : (key == entryKey) with
    | true =>
      rw [hEq] at hLookup
      cases hLookup
      exact hNo.1
    | false =>
      rw [hEq] at hLookup
      exact ih hNo.2 hLookup

theorem UnknownNoForeign.get {value : Unknown} (hNo : McpInboundClassification.Intent.UnknownNoForeign value)
    (key : List UInt16) :
    McpInboundClassification.Intent.UnknownNoForeign (value.get key) := by
  cases value with
  | object entries =>
    simp only [Unknown.get]
    cases hLookup : entries.lookup key with
    | none => simp [Option.getD]; trivial
    | some val =>
      simp only [Option.getD_some]
      exact UnknownNoForeign.entries_lookup hNo hLookup
  | _ => simp [Unknown.get]; trivial

theorem UnknownNoForeign.list_mem {elements : List Unknown} {elem : Unknown}
    (hNo : McpInboundClassification.Intent.UnknownNoForeignList elements)
    (hMem : elem ∈ elements) :
    McpInboundClassification.Intent.UnknownNoForeign elem := by
  induction elements with
  | nil => cases hMem
  | cons head tail ih =>
    simp only [McpInboundClassification.Intent.UnknownNoForeignList] at hNo
    rcases List.mem_cons.1 hMem with rfl | hTail
    · exact hNo.1
    · exact ih hNo.2 hTail

mutual
theorem UnknownNoForeign.of_noForeign {value : Unknown} (h : value.noForeign = true) :
    McpInboundClassification.Intent.UnknownNoForeign value := by
  cases value with
  | foreign _ => simp [Unknown.noForeign] at h
  | array elements =>
    simp only [Unknown.noForeign] at h
    exact UnknownNoForeignList.of_noForeign h
  | object entries =>
    simp only [Unknown.noForeign] at h
    exact UnknownNoForeignEntries.of_noForeign h
  | _ => simp [McpInboundClassification.Intent.UnknownNoForeign]

theorem UnknownNoForeignList.of_noForeign {elements : List Unknown} (h : Unknown.noForeignList elements = true) :
    McpInboundClassification.Intent.UnknownNoForeignList elements := by
  cases elements with
  | nil => trivial
  | cons head tail =>
    simp only [Unknown.noForeignList, Bool.and_eq_true] at h
    exact ⟨UnknownNoForeign.of_noForeign h.1, UnknownNoForeignList.of_noForeign h.2⟩

theorem UnknownNoForeignEntries.of_noForeign {entries : List (List UInt16 × Unknown)}
    (h : Unknown.noForeignEntries entries = true) :
    McpInboundClassification.Intent.UnknownNoForeignEntries entries := by
  cases entries with
  | nil => trivial
  | cons head tail =>
    rcases head with ⟨_, entryVal⟩
    simp only [Unknown.noForeignEntries, Bool.and_eq_true] at h
    exact ⟨UnknownNoForeign.of_noForeign h.1, UnknownNoForeignEntries.of_noForeign h.2⟩
end

mutual
theorem UnknownNoForeign.to_noForeign {value : Unknown}
    (h : McpInboundClassification.Intent.UnknownNoForeign value) :
    value.noForeign = true := by
  cases value with
  | foreign _ => exact False.elim h
  | array elements =>
    simp only [McpInboundClassification.Intent.UnknownNoForeign] at h
    exact UnknownNoForeignList.to_noForeign h
  | object entries =>
    simp only [McpInboundClassification.Intent.UnknownNoForeign] at h
    exact UnknownNoForeignEntries.to_noForeign h
  | _ => rfl

theorem UnknownNoForeignList.to_noForeign {elements : List Unknown}
    (h : McpInboundClassification.Intent.UnknownNoForeignList elements) :
    Unknown.noForeignList elements = true := by
  cases elements with
  | nil => rfl
  | cons head tail =>
    simp only [McpInboundClassification.Intent.UnknownNoForeignList] at h
    simp only [Unknown.noForeignList, Bool.and_eq_true]
    exact ⟨UnknownNoForeign.to_noForeign h.1, UnknownNoForeignList.to_noForeign h.2⟩

theorem UnknownNoForeignEntries.to_noForeign {entries : List (List UInt16 × Unknown)}
    (h : McpInboundClassification.Intent.UnknownNoForeignEntries entries) :
    Unknown.noForeignEntries entries = true := by
  cases entries with
  | nil => rfl
  | cons head tail =>
    rcases head with ⟨_, entryVal⟩
    simp only [McpInboundClassification.Intent.UnknownNoForeignEntries] at h
    simp only [Unknown.noForeignEntries, Bool.and_eq_true]
    exact ⟨UnknownNoForeign.to_noForeign h.1, UnknownNoForeignEntries.to_noForeign h.2⟩
end

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem isPlainObject.wp_proof :
    isPlainObject.spec (GF := GF) := by
  intro value valueModel
  iintro %post ⟨#Hval, %hNotForeign⟩ Hpost
  cases valueModel with
  | foreign _ => simp [Unknown.isForeign] at hNotForeign
  | «undefined» =>
    iunfold unknownAt at Hval; icases Hval with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost
    isplit; · iunfold unknownAt; ipureintro; rfl
    · ipureintro; constructor <;> intro h; cases h; rcases h with ⟨_, h⟩; cases h
  | «null» =>
    iunfold unknownAt at Hval; icases Hval with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost
    isplit; · iunfold unknownAt; ipureintro; rfl
    · ipureintro; constructor <;> intro h; cases h; rcases h with ⟨_, h⟩; cases h
  | bool _ =>
    iunfold unknownAt at Hval; icases Hval with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost
    isplit; · iunfold unknownAt; ipureintro; rfl
    · ipureintro; constructor <;> intro h; cases h; rcases h with ⟨_, h⟩; cases h
  | number _ =>
    iunfold unknownAt at Hval; icases Hval with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost
    isplit; · iunfold unknownAt; ipureintro; rfl
    · ipureintro; constructor <;> intro h; cases h; rcases h with ⟨_, h⟩; cases h
  | string _ =>
    iunfold unknownAt at Hval; icases Hval with %rfl
    wp_rec; wp_pures; imodintro; iapply Hpost
    isplit; · iunfold unknownAt; ipureintro; rfl
    · ipureintro; constructor <;> intro h; cases h; rcases h with ⟨_, h⟩; cases h
  | array elements =>
    ihave #Hcopy := Hval
    iunfold unknownAt at Hval
    icases Hval with ⟨%cell, %values, %rfl, Hcell, Hentries⟩
    wp_rec; wp_pures
    wp_apply (wp_unknownIsArray (m := .array elements) rfl) $$ [Hcopy] with ⟨#Hafter⟩
    · iexact Hcopy
    wp_pures; imodintro; iapply Hpost
    isplit; · iexact Hafter
    · ipureintro; constructor <;> intro h; cases h; rcases h with ⟨_, h⟩; cases h
  | object entries =>
    ihave #Hcopy := Hval
    iunfold unknownAt at Hval
    icases Hval with ⟨%cell, %values, ⟨%rfl, %hKeys⟩, Hcell, Hentries⟩
    wp_rec; wp_pures
    wp_apply (wp_unknownIsArray (m := .object entries) rfl) $$ [Hcopy] with ⟨#Hafter⟩
    · iexact Hcopy
    wp_pures; imodintro; iapply Hpost
    isplit; · iexact Hafter
    · ipureintro; constructor <;> intro _; exact ⟨entries, rfl⟩; rfl


theorem arrayAt_strElem_to_unknownAt {loc : Loc} {strs : List (List UInt16)} :
    arrayAt (GF := GF) loc DFrac.discard strElem strs ⊢
      unknownAt (GF := GF) il_val(#(.loc loc)) (.array (strs.map Unknown.string)) := by
  iintro H
  iunfold arrayAt at H
  icases H with ⟨%values, Hcell, Helements⟩
  iapply (unknownAt_array (GF := GF)).2
  iexists loc
  isplitr; · ipureintro; rfl
  iunfold arrayAt
  iexists values
  isplitl [Hcell]; · iexact Hcell
  have hList : ∀ vs ms, bigSepL2 (fun _ => strElem (GF := GF)) vs ms ⊢
      bigSepL2 (fun _ => unknownAt (GF := GF)) vs (ms.map Unknown.string) := by
    intro vs ms
    induction vs generalizing ms with
    | nil =>
      cases ms with
      | nil => simp [bigSepL2]
      | cons _ _ => simp [bigSepL2]
    | cons v vt ih =>
      cases ms with
      | nil => simp [bigSepL2]
      | cons m mt =>
        simp only [List.map_cons, bigSepL2]
        iintro ⟨Hv, Hrest⟩
        isplitl [Hv]
        · iunfold unknownAt; iexact Hv
        · iapply ih $$ Hrest
  iapply hList $$ Helements

end

end McpInboundClassification.src.shared.envelope
