import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.carriesValidModernEnvelopeClaim
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Spec.src.shared.envelope.envelopeClaimVersion
import McpInboundClassification.Triple.src.shared.protocolEras.Triples.Defs
import McpInboundClassification.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpInboundClassification.Spec.src.shared.envelope.requestMetaOf
import McpInboundClassification.Spec.src.shared.envelope.validateEnvelopeMeta
import McpInboundClassification.Proof.src.shared.envelope.validateEnvelopeMeta

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem carriesValidModernEnvelopeClaim.wp_core
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (wp_envelopeClaimVersion : src.shared.envelope.envelopeClaimVersion.spec (GF := GF))
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF))
    (wp_requestMetaOf : src.shared.envelope.requestMetaOf.spec (GF := GF)) :
    carriesValidModernEnvelopeClaim.spec (GF := GF) := by
  intro boundary hContract params paramsModel
  iintro %post ⟨#Hparams, %hNoForeign⟩ Hpost
  wp_rec
  wp_pures
  wp_apply (wp_hasEnvelopeClaim params paramsModel) $$ [] with %hasOut HhasOut
  · isplit
    · iexact Hparams
    · ipureintro; exact hNoForeign
  icases HhasOut with (⟨%hasClaim, %rfl, -, %hHasEns⟩ | ⟨%thrown, %rfl, -, %hHasThrows⟩)
  · cases hasClaim with
    | false =>
      wp_pures; imodintro; iapply Hpost; ileft
      iexists false
      isplitr; · ipureintro; rfl
      isplitr; · iexact Hparams
      ipureintro; constructor
      · intro h; cases h
      · intro ⟨claimed, _, metaEntries, hME, hLook, _⟩
        have hHas : McpInboundClassification.Intent.HasClaim paramsModel :=
          ⟨metaEntries, hME, by rw [hLook]; rfl⟩
        have hT := hHasEns.2 hHas; cases hT
    | true =>
      wp_pures
      wp_apply (wp_envelopeClaimVersion params paramsModel) $$ [] with %verOut HverOut
      · isplit
        · iexact Hparams
        · ipureintro; exact hNoForeign
      icases HverOut with (⟨%verOpt, %rfl, -, %hVerEns⟩ | ⟨%thrown, %rfl, -, %hVerThrows⟩)
      · cases verOpt with
        | none =>
          simp only [optionVal]
          wp_pures; imodintro; iapply Hpost; ileft
          iexists false
          isplitr; · ipureintro; rfl
          isplitr; · iexact Hparams
          ipureintro; constructor
          · intro h; cases h
          · intro ⟨claimed, _, metaEntries, hME, hLook, _⟩
            have hSome := (hVerEns claimed).2 ⟨metaEntries, hME, hLook⟩
            cases hSome
        | some claimed =>
          simp only [optionVal]
          wp_pures
          wp_apply (wp_isModernProtocolVersion claimed) $$ [] with %isMod %hIsMod
          · ipureintro; trivial
          cases isMod with
          | false =>
            have hNotMod : ¬ McpInboundClassification.Intent.IsModernProtocolVersion claimed := by
              intro hM; have hT := hIsMod.2 hM; cases hT
            wp_pures; imodintro; iapply Hpost; ileft
            iexists false
            isplitr; · ipureintro; rfl
            isplitr; · iexact Hparams
            ipureintro; constructor
            · intro h; cases h
            · intro ⟨c', hMod', metaEntries', hME', hLook', _⟩
              have hClaimSome : some claimed = some c' := by
                have hA := (hVerEns claimed).1 rfl
                have hB : McpInboundClassification.Intent.ClaimedVersion paramsModel c' := ⟨metaEntries', hME', hLook'⟩
                rcases hA with ⟨me1, ⟨pe1, hPE1, hL1⟩, hK1⟩
                dsimp only at hPE1
                rcases hB with ⟨me2, ⟨pe2, hPE2, hL2⟩, hK2⟩
                rw [hPE1] at hPE2; injection hPE2 with hPEq; subst hPEq
                rw [hL1] at hL2; injection hL2 with hOEq; injection hOEq with hMEq; subst hMEq
                rw [hK1] at hK2; injection hK2 with hSEq; injection hSEq with hEq; exact congrArg some hEq
              injection hClaimSome with hEqC
              subst hEqC
              exact False.elim (hNotMod hMod')
          | true =>
            have hModProp := hIsMod.1 rfl
            wp_pures
            wp_apply (wp_requestMetaOf params paramsModel) $$ [] with %metaOut HmetaOut
            · isplit
              · iexact Hparams
              · ipureintro; exact hNoForeign
            icases HmetaOut with (⟨%metaVal, %metaOpt, %rfl, -, HmetaNullable, %hMetaEns⟩ | ⟨%thrown, %rfl, -, %hMetaThrows⟩)
            · rcases hMetaEns with ⟨metaEntries, rfl, hME⟩ | ⟨hNone, hNoME⟩
              · 
                isimp only [nullable_some] at HmetaNullable
                ihave #HmetaKeep := HmetaNullable
                ihave #HmetaUnfold := HmetaKeep
                iunfold unknownAt at HmetaUnfold
                icases HmetaUnfold with ⟨%metaLoc, %metaVals, ⟨%rfl, -⟩, -, -⟩
                wp_pures
                wp_apply (src.shared.envelope.validateEnvelopeMeta.wp_core boundary hContract .frozen il_val(#(.loc metaLoc)) (.object metaEntries))
                    $$ [] with %valOut HvalOut
                · isplitl []
                  · iexact HmetaKeep
                  · ipureintro; trivial
                icases HvalOut with (⟨%issuesLoc, %issuesList, %rfl, -, Harr, %hIssuesEns⟩ | ⟨%thrown, %rfl, -, %hValThrows⟩)
                · wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures
                  wp_apply (wp_arrayLength) $$ [Harr] with Harr
                  · iexact Harr
                  wp_pures; imodintro; iapply Hpost; ileft
                  iexists (decide ((issuesList.length : Int) = 0))
                  isplitr; · ipureintro; rfl
                  isplitr; · iexact Hparams
                  ipureintro
                  have hClaimed : McpInboundClassification.Intent.ClaimedVersion paramsModel claimed :=
                    (hVerEns claimed).1 rfl
                  have hMEClaim : metaEntries.lookup McpInboundClassification.Intent.protocolVersionMetaKey = some (.string claimed) := by
                    rcases hClaimed with ⟨me2, hME2, hK2⟩
                    rcases hME with ⟨pe1, hPE1, hL1⟩
                    dsimp only at hPE1
                    rcases hME2 with ⟨pe2, hPE2, hL2⟩
                    rw [hPE1] at hPE2; injection hPE2 with hPEq; subst hPEq
                    rw [hL1] at hL2; injection hL2 with hOEq; injection hOEq with hMEq; subst hMEq
                    exact hK2
                  dsimp only [src.shared.envelope.validateEnvelopeMeta.ensures] at hIssuesEns
                  constructor
                  · intro hLen0
                    have hNil : issuesList = [] := List.eq_nil_of_length_eq_zero (by simpa using hLen0)
                    rw [hNil] at hIssuesEns
                    exact ⟨claimed, hModProp, metaEntries, hME, hMEClaim, hIssuesEns.symm⟩
                  · intro ⟨c', hMod', me', hME', hK', hIss'⟩
                    rcases hME with ⟨pe1, hPE1, hL1⟩
                    dsimp only at hPE1
                    rcases hME' with ⟨pe2, hPE2, hL2⟩
                    dsimp only at hPE2
                    rw [hPE1] at hPE2; injection hPE2 with hPEq; subst hPEq
                    rw [hL1] at hL2; injection hL2 with hOEq; injection hOEq with hMEq; subst hMEq
                    rw [hIssuesEns, hIss']
                    simp
                · exact False.elim hValThrows
              · exfalso
                have ⟨me', hME', _⟩ := (hVerEns claimed).1 rfl
                exact hNoME me' hME'
            · exact False.elim hMetaThrows
      · exact False.elim hVerThrows
  · exact False.elim hHasThrows

theorem carriesValidModernEnvelopeClaim.wp_proof
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (wp_envelopeClaimVersion : src.shared.envelope.envelopeClaimVersion.spec (GF := GF))
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF))
    (wp_requestMetaOf : src.shared.envelope.requestMetaOf.spec (GF := GF))
    (_wp_validateEnvelopeMeta : src.shared.envelope.validateEnvelopeMeta.spec (GF := GF)) :
    carriesValidModernEnvelopeClaim.spec (GF := GF) :=
  carriesValidModernEnvelopeClaim.wp_core wp_hasEnvelopeClaim wp_envelopeClaimVersion
    wp_isModernProtocolVersion wp_requestMetaOf

end

end McpInboundClassification.src.shared.inboundClassification
