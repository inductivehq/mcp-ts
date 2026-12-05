import McpProtocolEras.TypeLemmas
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.src.shared.protocolEras.legacyProtocolVersions
import McpProtocolEras.Spec.src.shared.protocolEras.isModernProtocolVersion

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem legacyProtocolVersions.wp_proof
    (wp_isModernProtocolVersion : isModernProtocolVersion.spec (GF := GF)) :
    legacyProtocolVersions.spec (GF := GF) := by
  intro permission versions versions₀
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  wp_apply (wp_checkReference_loc versions) $$ [] with -
  · itrivial
  wp_pures
  wp_apply (wp_arrayFilterE (ms := versions₀) (P := strElem) (dq := permission.dfrac) (E := fun _ => iprop(False)) (g := fun version => !(decide (IsModernProtocolVersion version))) iprop(True) ?hCallback) $$ [Harray] with %outcome
    ⟨Harray, (⟨%newLocation, %rfl, Hnew⟩ | ⟨%thrown, %rfl, Hthrown⟩)⟩
  · intro value model
    iintro %hMember %Φ ⟨-, Helement⟩ HΦ
    icases Helement with %hValue
    subst hValue
    wp_rec
    wp_pures
    wp_apply (wp_isModernProtocolVersion model) $$ [] with %isModern %hIsModern
    · ipureintro
      trivial
    wp_pures
    imodintro
    iapply HΦ
    ileft
    ipureintro
    have hDecide : isModern = decide (IsModernProtocolVersion model) := by
      by_cases hModern : IsModernProtocolVersion model <;> simp_all
    rw [hDecide]
  · iframe Harray
  · imod arrayAt_toPerm permission $$ Hnew with Hnew
    wp_pures
    imodintro
    iapply Hpost
    ileft
    iexists newLocation
    iexists _
    iframe Harray Hnew
    ipureintro
    refine ⟨rfl, List.filter_sublist, fun version => ?_⟩
    dsimp only
    by_cases hModern : IsModernProtocolVersion version
    · have hDecide : decide (IsModernProtocolVersion version) = true := decide_eq_true hModern
      simp only [hModern, ↓reduceIte]
      exact List.count_eq_zero.mpr (by simp [hDecide])
    · have hDecide : decide (IsModernProtocolVersion version) = false := decide_eq_false hModern
      simp only [hModern, ↓reduceIte]
      exact List.count_filter (by simp [hDecide])
  · iexfalso
    iexact Hthrown

end

end McpProtocolEras.src.shared.protocolEras
