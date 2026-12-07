import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.isModernProtocolVersion
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem isModernProtocolVersion.wp_proof
    (wp_FIRST_MODERN_PROTOCOL_VERSION : FIRST_MODERN_PROTOCOL_VERSION.spec (GF := GF)) :
    isModernProtocolVersion.spec (GF := GF) := by
  intro version
  iintro %post _ Hpost
  wp_rec
  wp_pures
  wp_apply wp_FIRST_MODERN_PROTOCOL_VERSION $$ [] with %firstVersion ⟨%hFirst, -⟩
  · ipureintro; trivial
  subst hFirst
  wp_pures
  imodintro
  iapply Hpost
  ipureintro
  change utf16Le [0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38] version =
    decide (¬ version < utf16 "2026-07-28")
  have hModStr : ([0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38] : List UInt16) = utf16 "2026-07-28" := by
    decide
  rw [hModStr, utf16Le]
  have hLtIff : utf16Lt version (utf16 "2026-07-28") = true ↔ version < utf16 "2026-07-28" :=
    utf16Lt_iff_list_lex version (utf16 "2026-07-28")
  cases hLt : utf16Lt version (utf16 "2026-07-28")
  · simp [hLt] at hLtIff ⊢
    exact hLtIff
  · simp [hLt] at hLtIff ⊢
    exact hLtIff

end

end McpProbeClassifier.«core-internal».shared.protocolEras
