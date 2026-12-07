import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.isPlainObject

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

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

end McpInboundClassification.src.shared.inboundClassification
