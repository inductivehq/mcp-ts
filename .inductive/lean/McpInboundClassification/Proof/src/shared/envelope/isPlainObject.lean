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

end

end McpInboundClassification.src.shared.envelope
