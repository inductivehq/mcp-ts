import McpProtocolEras.TypeLemmas
import McpProtocolEras.Proof.src.shared.protocolEras.isModernProtocolVersion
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
  wp_apply wp_checkReference_loc $$ [] with %checked
  · itrivial
  wp_pures
  wp_apply (wp_arrayFilterE (l := versions) (dq := permission.dfrac) (P := strElem) (ms := versions₀) (g := fun version => decide (Intent.IsLegacyEra version)) (E := fun _ => iprop(False)) iprop(True) ?_) $$ [Harray] with %outcome
  · intro value model hMember
    iintro %Φ ⟨_, %hValue⟩ HΦ
    subst hValue
    wp_pures
    wp_apply (wp_isModernProtocolVersion model) $$ [] with %isModern %hIsModern
    · ipureintro
      trivial
    wp_pures
    imodintro
    iapply HΦ
    ileft
    ipureintro
    simp only [isModernProtocolVersion.ensures] at hIsModern
    have hLegacy := isLegacyEra_iff_not_isModernEra model
    cases isModern <;> simp_all
  · isplitl []
    · itrivial
    · iexact Harray
  iintro ⟨Harray, ⟨%newLocation, %rfl, Hnew⟩ | ⟨%thrown, %rfl, Hthrown⟩⟩
  · wp_pures
    imod arrayAt_toPerm permission $$ Hnew with Hnew
    imodintro
    iapply Hpost
    ileft
    iexists newLocation
    iexists _
    isplitr
    · ipureintro
      rfl
    · iframe Harray Hnew
      ipureintro
      exact rfl
  · iexfalso
    iexact Hthrown

end

end McpProtocolEras.src.shared.protocolEras
