import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.modernProtocolVersions
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.isModernProtocolVersion

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem modernProtocolVersions.wp_proof
    (wp_isModernProtocolVersion : isModernProtocolVersion.spec (GF := GF)) :
    modernProtocolVersions.spec (GF := GF) := by
  intro permission versions versionsModel
  iintro %post ⟨Hversions, -⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_checkReference_loc $$ [] with -
  · itrivial
  wp_pures
  let callback : Val := il_val%
    λ version,
      &exceptionDoThrows (
        return: injl(&«core-internal».shared.protocolEras.isModernProtocolVersion version))
  have hCallback : ∀ value model, model ∈ versionsModel →
      {{ emp ∗ strElem value model }} il(&callback &value)
      {{ (outcome : Val), RET outcome;
         (⌜outcome = il_val(injl(#(.bool (decide (¬ model < utf16 "2026-07-28")))))⌝) ∨
         (∃ thrown, ⌜outcome = il_val(injr(&thrown))⌝ ∗ False) }} := by
    intro value model _
    iintro %cbPost ⟨-, %hValue⟩ HcbPost
    subst hValue
    wp_rec
    wp_pures
    wp_apply (wp_isModernProtocolVersion model) $$ [] with %isModern %hEnsures
    · ipureintro
      trivial
    wp_pures
    rw [show isModern = decide (¬ model < utf16 "2026-07-28") from hEnsures]
    imodintro
    iapply HcbPost
    ileft
    ipureintro
    rfl
  wp_apply (wp_arrayFilterE (P := strElem) (ms := versionsModel)
      (g := fun candidate => decide (¬ candidate < utf16 "2026-07-28"))
      (E := fun _ => iprop(False)) emp hCallback) $$ [Hversions] with %outcome ⟨Hversions, Hfiltered⟩
  · isplitr [Hversions]
    · iempintro
    · iexact Hversions
  icases Hfiltered with (⟨%filteredLoc, %rfl, Hfiltered⟩ | ⟨%thrown, %rfl, %hFalse⟩)
  · wp_pures
    imod arrayAt_toPerm permission $$ Hfiltered with HfilteredPerm
    imodintro
    iapply Hpost
    ileft
    iexists filteredLoc, (versionsModel.filter (fun candidate => decide (¬ candidate < utf16 "2026-07-28")))
    isplitr
    · ipureintro
      rfl
    iframe Hversions HfilteredPerm
    ipureintro
    rfl
  · exact False.elim hFalse

end

end McpProbeClassifier.«core-internal».shared.protocolEras
