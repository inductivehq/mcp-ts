import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.validateEnvelopeMeta
import McpInboundClassification.Triple.src.wire.codec.WireCodec.Triples.Defs
import McpInboundClassification.Spec.src.wire.codec.WireCodec.validateEnvelopeMeta
import McpInboundClassification.Triple.src.wire.codec.Triples.Defs
import McpInboundClassification.Spec.src.wire.codec.codecForVersion
import McpInboundClassification.Spec.src.wire.codec.MODERN_WIRE_REVISION
import McpInboundClassification.Proof.src.wire.codec.MODERN_WIRE_REVISION

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem validateEnvelopeMeta.wp_core :
    validateEnvelopeMeta.spec (GF := GF) := by
  intro boundary hContract permission «meta» metaModel
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hCodecForVersion, hValidateMeta⟩ := hContract
  iintro %post ⟨Hmeta, -⟩ Hpost
  wp_rec
  wp_pures
  wp_apply src.wire.codec.MODERN_WIRE_REVISION.wp_proof $$ [] with %revision Hrevision
  · ipureintro; trivial
  icases Hrevision with ⟨%hRevision, -⟩
  wp_pures
  have hCodecCall := hCodecForVersion (some revision)
  simp only [optionVal] at hCodecCall
  wp_apply hCodecCall $$ [] with %codec ⟨%hIsMod, %hNotNull, %hNotUndef⟩
  · ipureintro; exact congrArg some hRevision
  wp_pures
  wp_apply (wp_checkReference_value codec (referenceTypeError (some "validateEnvelopeMeta") "call") hNotNull hNotUndef) $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hValidateMeta permission codec «meta» metaModel) $$ [Hmeta] with %issues %issuesModel Hissues
  · isplitl [Hmeta]
    · iexact Hmeta
    · ipureintro; exact hIsMod
  wp_pures
  imodintro
  iapply Hpost
  ileft
  icases Hissues with ⟨HmetaOut, Harray, %hIssuesEns⟩
  iexists issues, issuesModel
  iframe
  ipureintro
  exact ⟨rfl, hIssuesEns⟩

theorem validateEnvelopeMeta.wp_proof
    (_h_validateEnvelopeMeta : src.wire.codec.WireCodec.validateEnvelopeMeta.spec (GF := GF))
    (_h_codecForVersion : src.wire.codec.codecForVersion.spec (GF := GF))
    (_wp_MODERN_WIRE_REVISION : src.wire.codec.MODERN_WIRE_REVISION.spec (GF := GF)) :
    validateEnvelopeMeta.spec (GF := GF) :=
  validateEnvelopeMeta.wp_core

end

end McpInboundClassification.src.shared.envelope
