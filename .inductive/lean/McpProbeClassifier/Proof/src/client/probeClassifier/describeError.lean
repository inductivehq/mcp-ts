import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.describeError
import McpProbeClassifier.Triple.Error.Triples.Defs
import McpProbeClassifier.Spec.Error.instanceof
import McpProbeClassifier.Spec.Error.message
import McpProbeClassifier.Triple.String.Triples.Defs
import McpProbeClassifier.Spec.String.fromUnknown
import McpProbeClassifier.Proof.src.client.probeClassifier.isOpaqueFetchTypeError

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem describeError.wp_core :
    describeError.spec (GF := GF) := by
  intro discoverBoundary hContract error errorModel
  obtain ⟨_, _, _, _, _, hErrorInstanceof, _, hErrorMessage, hFromUnknown, _, _, _⟩ := hContract
  iintro %post ⟨#Herror, %hCells⟩ Hpost
  have hCell : errorModel.foreignIsCell := Unknown.foreignCells.isCell hCells
  wp_rec
  wp_pures
  wp_apply (hErrorInstanceof error errorModel) $$ [] with %isErr ⟨-, %hErr⟩
  · isplit
    · iexact Herror
    · ipureintro; trivial
  cases isErr with
  | false =>
    wp_pures
    wp_apply (hFromUnknown error errorModel) $$ [] with %msgStr ⟨-, -⟩
    · isplit
      · iexact Herror
      · ipureintro; trivial
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists msgStr
    isplitr
    · ipureintro; rfl
    iframe Herror
  | true =>
    obtain ⟨hNeNull, hNeUndef⟩ := hErr rfl
    ihave ⟨%hValNeNull, %hValNeUndef⟩ := unknownAt_ne_null_undefined hCell hNeNull hNeUndef $$ Herror
    wp_pures
    wp_apply (wp_checkReference_value error _ hValNeNull hValNeUndef) $$ [] with -
    · itrivial
    wp_pures
    wp_apply (hErrorMessage error) $$ [] with %msgStr -
    · ipureintro; trivial
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists msgStr
    isplitr
    · ipureintro; rfl
    iframe Herror

theorem describeError.wp_proof (_h_instanceof : Error.instanceof.spec (GF := GF))
    (_h_message : Error.message.spec (GF := GF))
    (_h_fromUnknown : String.fromUnknown.spec (GF := GF)) :
    describeError.spec (GF := GF) :=
  describeError.wp_core

end

end McpProbeClassifier.src.client.probeClassifier
