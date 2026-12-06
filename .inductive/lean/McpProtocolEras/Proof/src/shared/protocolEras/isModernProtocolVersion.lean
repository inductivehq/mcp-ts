import McpProtocolEras.TypeLemmas
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpProtocolEras.Spec.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION

namespace McpProtocolEras.src.shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem isLegacyEra_iff_not_isModernEra (version : List UInt16) :
    Intent.IsLegacyEra version ↔ ¬ Intent.IsModernEra version := by
  unfold Intent.IsLegacyEra Intent.IsModernEra
  exact List.not_le.symm

theorem isModernProtocolVersion.wp_proof
    (wp_FIRST_MODERN_PROTOCOL_VERSION : FIRST_MODERN_PROTOCOL_VERSION.spec (GF := GF)) :
    isModernProtocolVersion.spec (GF := GF) := by
  intro version
  iintro %post _ Hpost
  wp_rec
  wp_pures
  wp_apply wp_FIRST_MODERN_PROTOCOL_VERSION $$ [] with %first ⟨%hFirst, -⟩
  · ipureintro
    trivial
  subst hFirst
  wp_pures
  imodintro
  iapply Hpost
  ipureintro
  simp only [ensures, Intent.IsModernEra, Intent.firstModernProtocolVersion]
  rw [utf16Le_def]
  have hFirst : utf16 "2026-07-28" = [50, 48, 50, 54, 45, 48, 55, 45, 50, 56] := by decide
  rw [hFirst]
  have hLess := utf16Lt_iff_list_lex version [50, 48, 50, 54, 45, 48, 55, 45, 50, 56]
  have hLt : (version < [50, 48, 50, 54, 45, 48, 55, 45, 50, 56]) ↔
      List.Lex (· < ·) version [50, 48, 50, 54, 45, 48, 55, 45, 50, 56] := Iff.rfl
  rw [← hFirst] at hLess hLt ⊢
  constructor
  · intro hNot
    apply List.not_lt.mp
    intro hLess'
    have := hLess.mpr (hLt.mp hLess')
    simp_all
  · intro hLe
    have hNot : ¬ version < utf16 "2026-07-28" := List.not_lt.mpr hLe
    cases hResult : utf16Lt version (utf16 "2026-07-28")
    · rfl
    · exact absurd (hLt.mpr (hLess.mp hResult)) hNot

end

end McpProtocolEras.src.shared.protocolEras
