import McpProtocolEras.TypeLemmas
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.src.shared.protocolEras.modernProtocolVersions
import McpProtocolEras.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpProtocolEras.Models.ProtocolEraOrderLemmas

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem modernProtocolVersions.wp_proof
    (wp_isModernProtocolVersion : isModernProtocolVersion.spec (GF := GF)) :
    modernProtocolVersions.spec (GF := GF) := by
  intro permission versions versionModels
  iintro %post ⟨Hversions, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_checkReference_loc $$ []
  · itrivial
  iintro _
  wp_pures
  wp_apply (wp_arrayFilterE (l := versions) (dq := permission.dfrac) (ms := versionModels) (P := strElem) (E := fun _ => iprop(True))
    (g := fun version => decide (¬ version < Models.firstModernProtocolVersion))
    iprop(True) ?hf) $$ [Hversions] with %outcome ⟨Hversions, Houtcome⟩
  case hf =>
    intro value model _
    iintro %callPost ⟨-, %hElement⟩ HcallPost
    simp only at hElement
    subst hElement
    wp_rec
    wp_pures
    wp_apply wp_isModernProtocolVersion $$ [] with %isModern %hIsModern
    · itrivial
    wp_pures
    iapply HcallPost
    ileft
    ipureintro
    simp only [isModernProtocolVersion.ensures, Models.isModernVersion] at hIsModern
    cases isModern <;> simp_all
  · iframe
  icases Houtcome with (⟨%newLocation, %rfl, Hresult⟩ | ⟨%thrown, %rfl, -⟩)
  · wp_pures
    imod arrayAt_toPerm permission $$ Hresult with Hresult
    imodintro
    iapply Hpost
    ileft
    iexists newLocation
    iexists _
    iframe
    ipureintro
    exact ⟨rfl, rfl⟩
  · wp_pures
    imodintro
    iapply Hpost
    iright
    iexists thrown
    iframe
    ipureintro
    trivial

end

end McpProtocolEras.src.shared.protocolEras
