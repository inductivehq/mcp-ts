import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.isOpaqueFetchTypeError
import McpProbeClassifier.Triple.TypeError.Triples.Defs
import McpProbeClassifier.Spec.TypeError.instanceof
import McpProbeClassifier.Triple.Error.Triples.Defs
import McpProbeClassifier.Spec.Error.instanceof
import McpProbeClassifier.Spec.Error.name

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem unknownAt_ne_null_undefined {value : Val} {model : Unknown}
    (hCell : model.foreignIsCell) (hNeNull : model ≠ .null) (hNeUndef : model ≠ .undefined) :
    unknownAt (GF := GF) value model ⊢ ⌜value ≠ il_val(null) ∧ value ≠ il_val(undefined)⌝ := by
  cases model with
  | «null» => exact False.elim (hNeNull rfl)
  | «undefined» => exact False.elim (hNeUndef rfl)
  | bool _ => iunfold unknownAt; iintro %rfl; ipureintro; constructor <;> simp
  | number _ => iunfold unknownAt; iintro %rfl; ipureintro; constructor <;> simp
  | string _ => iunfold unknownAt; iintro %rfl; ipureintro; constructor <;> simp
  | array _ => iunfold unknownAt; iintro ⟨%cell, %vals, %rfl, -⟩; ipureintro; constructor <;> simp
  | object _ => iunfold unknownAt; iintro ⟨%cell, %vals, ⟨%rfl, -⟩, -⟩; ipureintro; constructor <;> simp
  | foreign inner =>
    iunfold unknownAt
    iintro %rfl
    ipureintro
    rcases hCell with ⟨cell, rfl⟩ | ⟨fn, par, body, rfl⟩ <;> constructor <;> simp

theorem unknownAt_foreign_eq {value inner : Val} :
    unknownAt (GF := GF) value (.foreign inner) ⊢ ⌜value = inner⌝ := by
  unfold unknownAt
  iintro %rfl
  ipureintro
  rfl

variable [Impls]

theorem isOpaqueFetchTypeError.wp_core :
    isOpaqueFetchTypeError.spec (GF := GF) := by
  intro discoverBoundary hContract error errorModel
  obtain ⟨_, _, _, _, hTypeErrorInstanceof, hErrorInstanceof, hErrorName, _, _, _, _, _⟩ := hContract
  iintro %post ⟨#Herror, %hCells⟩ Hpost
  have hCell : errorModel.foreignIsCell := Unknown.foreignCells.isCell hCells
  wp_rec
  wp_pures
  wp_apply (hTypeErrorInstanceof error errorModel) $$ [Herror] with %isTypeErr ⟨-, %hTypeErr⟩
  · isplit
    · iexact Herror
    · ipureintro; trivial
  cases isTypeErr with
  | true =>
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists true
    isplitr
    · ipureintro; rfl
    iframe Herror
    ipureintro
    intro inner hForeign hPlain
    have hContr := hTypeErr inner hForeign hPlain
    simp at hContr
  | false =>
    wp_pures
    wp_apply (hErrorInstanceof error errorModel) $$ [Herror] with %isErr ⟨-, %hErr⟩
    · isplit
      · iexact Herror
      · ipureintro; trivial
    cases isErr with
    | false =>
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists false
      isplitr
      · ipureintro; rfl
      iframe Herror
      ipureintro
      intro _ _ _; rfl
    | true =>
      obtain ⟨hNeNull, hNeUndef⟩ := hErr rfl
      ihave ⟨%hValNeNull, %hValNeUndef⟩ := unknownAt_ne_null_undefined hCell hNeNull hNeUndef $$ Herror
      wp_pures
      wp_apply (wp_checkReference_value error _ hValNeNull hValNeUndef) $$ [] with -
      · itrivial
      wp_pures
      wp_apply (hErrorName error) $$ [] with %nameVal %hNameEnsures
      · ipureintro; trivial
      wp_pures
      by_cases hPlainCase : ∃ inner, errorModel = .foreign inner ∧ discoverBoundary.isPlainError inner
      · obtain ⟨inner, rfl, hPlain⟩ := hPlainCase
        ihave %hValEq := unknownAt_foreign_eq $$ Herror
        subst hValEq
        have hNameError : nameVal = utf16 "Error" := hNameEnsures hPlain
        have hNotTypeError : decide (nameVal = [0x54, 0x79, 0x70, 0x65, 0x45, 0x72, 0x72, 0x6F, 0x72]) = false := by
          rw [hNameError]
          decide
        rw [hNotTypeError]
        imodintro
        iapply Hpost
        ileft
        iexists false
        isplitr
        · ipureintro; rfl
        iframe Herror
        ipureintro
        intro _ _ _; rfl
      · imodintro
        iapply Hpost
        ileft
        iexists (decide (nameVal = [0x54, 0x79, 0x70, 0x65, 0x45, 0x72, 0x72, 0x6F, 0x72]))
        isplitr
        · ipureintro; rfl
        iframe Herror
        ipureintro
        intro inner hForeign hPlain
        exact False.elim (hPlainCase ⟨inner, hForeign, hPlain⟩)

theorem isOpaqueFetchTypeError.wp_proof
    (_h_TypeError_instanceof : TypeError.instanceof.spec (GF := GF))
    (_h_Error_instanceof : Error.instanceof.spec (GF := GF))
    (_h_name : Error.name.spec (GF := GF)) :
    isOpaqueFetchTypeError.spec (GF := GF) :=
  isOpaqueFetchTypeError.wp_core

end

end McpProbeClassifier.src.client.probeClassifier
