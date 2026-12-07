import McpInboundClassification.TypeLemmas
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.modernOnlyStrictRejection
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Proof.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Triple.src.types.errors.UnsupportedProtocolVersionError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.UnsupportedProtocolVersionError.new

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in private theorem supportedObj_wp_alloc :
    {{ True }} il(allocObj["supported"])
    {{ l, RET il_val(#(.loc l));
       l ↦ some il_val(#0) ∗
       (l .ₗ "supported") ↦ some il_val(#(.int 0)) }} := by
  iintro %Φ _ HΦ
  iapply wp_allocObj _ (by decide)
  · itrivial
  iintro %l !> Hl
  iapply HΦ
  simp only [fieldCells]
  icases Hl with ⟨H0, H1, -⟩
  iframe

theorem modernOnlyStrictRejection.wp_core :
    modernOnlyStrictRejection.spec (GF := GF) := by
  intro boundary hContract p route route₀ supportedVersions supportedVersions₀
  have ⟨_, _, _, _, _, _, _, _, hProtoNew, _, _, _, _, hUnsuppNew, _, _⟩ := hContract
  iintro %Φ ⟨Hroute, Harr, -⟩ Hpost
  iunfold InboundLegacyRoute.own at Hroute
  icases Hroute with ⟨HoutOwn, %hKindEq⟩
  cases route₀ with
  | modern_request _ _ | modern_notification _ _ | reject _ _ _ _ _ _ _ =>
    simp only [InboundClassificationOutcome.Model.kind] at hKindEq
    exact absurd hKindEq (by decide)
  | legacy reason requestedVersion =>
    iunfold InboundClassificationOutcome.own at HoutOwn
    icases HoutOwn with ⟨%routeLoc, %rfl, HidRoute, HkindCell, HreasonCell, %hReasonValid, HreqVerCell⟩
    wp_rec
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    unfold InboundLegacyRouteReason.valid at hReasonValid
    rcases hReasonValid with hR | hR | hR | hR | hR | hR
    · subst hR
      wp_pures
      try (wp_if_true; wp_pures)
      wp_apply (hProtoNew (-32000) [0x4D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x20, 0x6E, 0x6F, 0x74, 0x20, 0x61, 0x6C, 0x6C, 0x6F, 0x77, 0x65, 0x64, 0x2E] il_val(undefined) Unknown.undefined)
        $$ [] with %errVal ⟨-, %hCode, %hMsg, %hData, %hNN, %hNU⟩
      · isplit
        · iunfold unknownAt; ipureintro; rfl
        · ipureintro; trivial
      wp_pures
      have hRungValid : InboundValidationRung.valid [0x68, 0x74, 0x74, 0x70, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] := by
        unfold InboundValidationRung.valid; left; rfl
      wp_apply (rejection.wp_core boundary hContract p
        [0x68, 0x74, 0x74, 0x70, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64]
        [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x6F, 0x6E, 0x6C, 0x79, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x2D, 0x6E, 0x6F, 0x74, 0x2D, 0x61, 0x6C, 0x6C, 0x6F, 0x77, 0x65, 0x64]
        405 errVal true) $$ [] with %rejOut HrejOut
      · ipureintro; exact ⟨hRungValid, hNN, hNU⟩
      icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hFalse⟩)
      · wp_pures; imodintro; iapply Hpost; ileft
        iexists rejVal, (some rejModel)
        isplitr; · ipureintro; rfl
        isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
        · iunfold InboundLegacyRoute.own; isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
          · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
            iframe; ipureintro; unfold InboundLegacyRouteReason.valid; left; rfl
          · ipureintro; rfl
        isplitl [Harr]; · iexact Harr
        isplitl [HrejOwn]; · simp only [nullable_some]; iexact HrejOwn
        ipureintro
        dsimp only [modernOnlyStrictRejection.ensures, McpInboundClassification.Intent.modernOnlyStrictRules] at *
        dsimp only [rejection.ensures] at hRejEns
        rw [hRejEns]
        refine ⟨fun _ => ⟨_, _, _, _, _, _, rfl⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          · rcases h with h1 | h1 <;> exact absurd h1 (by decide)
      · exact False.elim hFalse
    · subst hR
      wp_pures
      try (wp_if_false; wp_pures)
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      cases hReq : requestedVersion with
      | none =>
        simp only [optionVal]
        wp_pures; wp_if_true; wp_pures
        wp_apply (wp_arrayCopy (location := supportedVersions) (fraction := p.dfrac) (P := strElem) (ms := supportedVersions₀))
          $$ Harr with %newLoc ⟨Harr, HnewArr⟩
        imod (arrayAt_toPerm .frozen) $$ HnewArr with HnewArr
        isimp only [Perm.dfrac_frozen] at HnewArr
        ihave #HnewUnk := src.shared.envelope.arrayAt_strElem_to_unknownAt $$ HnewArr
        wp_pures
        let entries : List (List UInt16 × Unknown) :=
          [(utf16 "supported", .array (supportedVersions₀.map Unknown.string))]
        wp_apply (wp_objectLit (GF := GF) (es := entries) (ws := [il_val(#(.loc newLoc))])
          (by simp only [entries, List.map_cons, List.map_nil]; decide) ?_) $$ []
        · rfl
        · simp only [entries, List.map_cons, List.map_nil, unknownList]
          isplitl []
          · iexact HnewUnk
          · itrivial
        iintro %o₁ #Ho₁Unk
        wp_pures
        wp_apply (hProtoNew (-32022)
          [0x55, 0x6E, 0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x3A, 0x20, 0x74, 0x68, 0x65, 0x20, 0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x20, 0x64, 0x69, 0x64, 0x20, 0x6E, 0x6F, 0x74, 0x20, 0x6E, 0x61, 0x6D, 0x65, 0x20, 0x61, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]
          il_val(#(.loc o₁)) (.object entries))
          $$ [] with %errVal ⟨-, %hErrCode, %hErrMsg, %hErrData, %hErrNN, %hErrNU⟩
        · isplit
          · iexact Ho₁Unk
          · ipureintro; trivial
        have hSupLook : entries.lookup (utf16 "supported") = some (.array (supportedVersions₀.map Unknown.string)) := by
          simp [entries, List.lookup]
        have hReqLook : entries.lookup (utf16 "requested") = none := by
          simp [entries, List.lookup]
          rw [show (utf16 "requested" == utf16 "supported") = false by decide]
        wp_pures
        have hRungValid : InboundValidationRung.valid [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E] := by
          unfold InboundValidationRung.valid; right; right; left; rfl
        wp_apply (rejection.wp_core boundary hContract p
          [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E]
          [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x6F, 0x6E, 0x6C, 0x79, 0x2D, 0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x2D, 0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65]
          400 errVal true) $$ [] with %rejOut HrejOut
        · ipureintro; exact ⟨hRungValid, hErrNN, hErrNU⟩
        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hFalse⟩)
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists rejVal, (some rejModel)
          isplitr; · ipureintro; rfl
          isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
          · iunfold InboundLegacyRoute.own; isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
            · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
              iframe; isplitr
              · ipureintro; unfold InboundLegacyRouteReason.valid; right; left; rfl
              · dsimp only [optionVal]; iexact HreqVerCell
            · ipureintro; rfl
          isplitl [Harr]; · iexact Harr
          isplitl [HrejOwn]; · simp only [nullable_some]; iexact HrejOwn
          ipureintro
          dsimp only [modernOnlyStrictRejection.ensures, McpInboundClassification.Intent.modernOnlyStrictRules] at *
          dsimp only [rejection.ensures] at hRejEns
          rw [hRejEns, hErrCode, hErrData]
          refine ⟨fun h => absurd h (by decide), fun h => ?_, fun h => absurd h (by decide), fun _ => ?_⟩
          · rcases h with h1 | h1 <;> exact absurd h1 (by decide)
          · exact ⟨_, _, _, _, _, rfl, entries, rfl, hSupLook, hReqLook⟩
        · exact False.elim hFalse
      | some reqVer =>
        simp only [optionVal]
        wp_pures; wp_if_false; wp_pures
        wp_apply src.types.types.UnsupportedProtocolVersionErrorData.wp_alloc $$ [] with %o₂ ⟨Ho₂Id, Ho₂Sup, Ho₂Req⟩
        · itrivial
        wp_pures
        wp_apply (wp_arrayCopy (location := supportedVersions) (fraction := p.dfrac) (P := strElem) (ms := supportedVersions₀))
          $$ Harr with %newLoc ⟨Harr, HnewArr⟩
        wp_pures; wp_store; wp_pures; wp_store; wp_pures
        imod (arrayAt_toPerm .frozen) $$ HnewArr with HnewArr
        imod (src.types.types.UnsupportedProtocolVersionErrorData.toPermCells .exclusive)
          $$ Ho₂Id Ho₂Sup HnewArr Ho₂Req with HdataOwn
        have hU := hUnsuppNew il_val(#(.loc o₂)) ⟨supportedVersions₀, reqVer⟩ none
        simp only [optionVal] at hU
        wp_apply (hU)
          $$ [HdataOwn] with %data₁ %errVal ⟨Hdata₁, %hErrCode, %hErrNN, %hErrNU, %entries, %hErrData, %hSupLook, %hReqLook⟩
        · isplitl [HdataOwn]
          · iexact HdataOwn
          · ipureintro; trivial
        wp_pures
        have hRungValid : InboundValidationRung.valid [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E] := by
          unfold InboundValidationRung.valid; right; right; left; rfl
        wp_apply (rejection.wp_core boundary hContract p
          [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E]
          [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x6F, 0x6E, 0x6C, 0x79, 0x2D, 0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x2D, 0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65]
          400 errVal true) $$ [] with %rejOut HrejOut
        · ipureintro; exact ⟨hRungValid, hErrNN, hErrNU⟩
        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hFalse⟩)
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists rejVal, (some rejModel)
          isplitr; · ipureintro; rfl
          isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
          · iunfold InboundLegacyRoute.own; isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
            · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
              iframe; isplitr
              · ipureintro; unfold InboundLegacyRouteReason.valid; right; left; rfl
              · dsimp only [optionVal]; iexact HreqVerCell
            · ipureintro; rfl
          isplitl [Harr]; · iexact Harr
          isplitl [HrejOwn]; · simp only [nullable_some]; iexact HrejOwn
          ipureintro
          dsimp only [modernOnlyStrictRejection.ensures, McpInboundClassification.Intent.modernOnlyStrictRules] at *
          dsimp only [rejection.ensures] at hRejEns
          rw [hRejEns, hErrCode, hErrData]
          refine ⟨fun h => absurd h (by decide), fun h => ?_, fun h => absurd h (by decide), fun _ => ?_⟩
          · rcases h with h1 | h1 <;> exact absurd h1 (by decide)
          · exact ⟨_, _, _, _, _, rfl, entries, rfl, hSupLook, hReqLook⟩
        · exact False.elim hFalse
    · subst hR
      wp_pures
      try (wp_if_false; wp_pures)
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      cases hReq : requestedVersion with
      | none =>
        simp only [optionVal]
        wp_pures; wp_if_true; wp_pures
        wp_apply (wp_arrayCopy (location := supportedVersions) (fraction := p.dfrac) (P := strElem) (ms := supportedVersions₀))
          $$ Harr with %newLoc ⟨Harr, HnewArr⟩
        imod (arrayAt_toPerm .frozen) $$ HnewArr with HnewArr
        isimp only [Perm.dfrac_frozen] at HnewArr
        ihave #HnewUnk := src.shared.envelope.arrayAt_strElem_to_unknownAt $$ HnewArr
        wp_pures
        let entries : List (List UInt16 × Unknown) :=
          [(utf16 "supported", .array (supportedVersions₀.map Unknown.string))]
        wp_apply (wp_objectLit (GF := GF) (es := entries) (ws := [il_val(#(.loc newLoc))])
          (by simp only [entries, List.map_cons, List.map_nil]; decide) ?_) $$ []
        · rfl
        · simp only [entries, List.map_cons, List.map_nil, unknownList]
          isplitl []
          · iexact HnewUnk
          · itrivial
        iintro %o₁ #Ho₁Unk
        wp_pures
        wp_apply (hProtoNew (-32022)
          [0x55, 0x6E, 0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x3A, 0x20, 0x74, 0x68, 0x65, 0x20, 0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x20, 0x64, 0x69, 0x64, 0x20, 0x6E, 0x6F, 0x74, 0x20, 0x6E, 0x61, 0x6D, 0x65, 0x20, 0x61, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]
          il_val(#(.loc o₁)) (.object entries))
          $$ [] with %errVal ⟨-, %hErrCode, %hErrMsg, %hErrData, %hErrNN, %hErrNU⟩
        · isplit
          · iexact Ho₁Unk
          · ipureintro; trivial
        have hSupLook : entries.lookup (utf16 "supported") = some (.array (supportedVersions₀.map Unknown.string)) := by
          simp [entries, List.lookup]
        have hReqLook : entries.lookup (utf16 "requested") = none := by
          simp [entries, List.lookup]
          rw [show (utf16 "requested" == utf16 "supported") = false by decide]
        wp_pures
        have hRungValid : InboundValidationRung.valid [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E] := by
          unfold InboundValidationRung.valid; right; right; left; rfl
        wp_apply (rejection.wp_core boundary hContract p
          [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E]
          [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x6F, 0x6E, 0x6C, 0x79, 0x2D, 0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x2D, 0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65]
          400 errVal true) $$ [] with %rejOut HrejOut
        · ipureintro; exact ⟨hRungValid, hErrNN, hErrNU⟩
        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hFalse⟩)
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists rejVal, (some rejModel)
          isplitr; · ipureintro; rfl
          isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
          · iunfold InboundLegacyRoute.own; isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
            · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
              iframe; isplitr
              · ipureintro; unfold InboundLegacyRouteReason.valid; right; right; left; rfl
              · dsimp only [optionVal]; iexact HreqVerCell
            · ipureintro; rfl
          isplitl [Harr]; · iexact Harr
          isplitl [HrejOwn]; · simp only [nullable_some]; iexact HrejOwn
          ipureintro
          dsimp only [modernOnlyStrictRejection.ensures, McpInboundClassification.Intent.modernOnlyStrictRules] at *
          dsimp only [rejection.ensures] at hRejEns
          rw [hRejEns, hErrCode, hErrData]
          refine ⟨fun h => absurd h (by decide), fun h => ?_, fun h => absurd h (by decide), fun _ => ?_⟩
          · rcases h with h1 | h1 <;> exact absurd h1 (by decide)
          · exact ⟨_, _, _, _, _, rfl, entries, rfl, hSupLook, hReqLook⟩
        · exact False.elim hFalse
      | some reqVer =>
        simp only [optionVal]
        wp_pures; wp_if_false; wp_pures
        wp_apply src.types.types.UnsupportedProtocolVersionErrorData.wp_alloc $$ [] with %o₂ ⟨Ho₂Id, Ho₂Sup, Ho₂Req⟩
        · itrivial
        wp_pures
        wp_apply (wp_arrayCopy (location := supportedVersions) (fraction := p.dfrac) (P := strElem) (ms := supportedVersions₀))
          $$ Harr with %newLoc ⟨Harr, HnewArr⟩
        wp_pures; wp_store; wp_pures; wp_store; wp_pures
        imod (arrayAt_toPerm .frozen) $$ HnewArr with HnewArr
        imod (src.types.types.UnsupportedProtocolVersionErrorData.toPermCells .exclusive)
          $$ Ho₂Id Ho₂Sup HnewArr Ho₂Req with HdataOwn
        have hU := hUnsuppNew il_val(#(.loc o₂)) ⟨supportedVersions₀, reqVer⟩ none
        simp only [optionVal] at hU
        wp_apply (hU)
          $$ [HdataOwn] with %data₁ %errVal ⟨Hdata₁, %hErrCode, %hErrNN, %hErrNU, %entries, %hErrData, %hSupLook, %hReqLook⟩
        · isplitl [HdataOwn]
          · iexact HdataOwn
          · ipureintro; trivial
        wp_pures
        have hRungValid : InboundValidationRung.valid [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E] := by
          unfold InboundValidationRung.valid; right; right; left; rfl
        wp_apply (rejection.wp_core boundary hContract p
          [0x65, 0x72, 0x61, 0x2D, 0x63, 0x6C, 0x61, 0x73, 0x73, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E]
          [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x6F, 0x6E, 0x6C, 0x79, 0x2D, 0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x2D, 0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65]
          400 errVal true) $$ [] with %rejOut HrejOut
        · ipureintro; exact ⟨hRungValid, hErrNN, hErrNU⟩
        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hFalse⟩)
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists rejVal, (some rejModel)
          isplitr; · ipureintro; rfl
          isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
          · iunfold InboundLegacyRoute.own; isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
            · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
              iframe; isplitr
              · ipureintro; unfold InboundLegacyRouteReason.valid; right; right; left; rfl
              · dsimp only [optionVal]; iexact HreqVerCell
            · ipureintro; rfl
          isplitl [Harr]; · iexact Harr
          isplitl [HrejOwn]; · simp only [nullable_some]; iexact HrejOwn
          ipureintro
          dsimp only [modernOnlyStrictRejection.ensures, McpInboundClassification.Intent.modernOnlyStrictRules] at *
          dsimp only [rejection.ensures] at hRejEns
          rw [hRejEns, hErrCode, hErrData]
          refine ⟨fun h => absurd h (by decide), fun h => ?_, fun h => absurd h (by decide), fun _ => ?_⟩
          · rcases h with h1 | h1 <;> exact absurd h1 (by decide)
          · exact ⟨_, _, _, _, _, rfl, entries, rfl, hSupLook, hReqLook⟩
        · exact False.elim hFalse
    · subst hR
      wp_pures
      try (wp_if_false; wp_pures)
      imodintro; iapply Hpost; ileft
      iexists il_val(undefined), none
      isplitr; · ipureintro; rfl
      isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
      · iunfold InboundLegacyRoute.own; isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
        · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
          iframe; ipureintro; unfold InboundLegacyRouteReason.valid; right; right; right; left; rfl
        · ipureintro; rfl
      isplitl [Harr]; · iexact Harr
      isplitr; · simp only [nullable_none]; itrivial
      ipureintro
      dsimp only [modernOnlyStrictRejection.ensures, McpInboundClassification.Intent.modernOnlyStrictRules]
      refine ⟨fun h => absurd h (by decide), fun h => ?_, fun _ => rfl, fun h => ?_⟩ <;>
        · rcases h with h1 | h1 <;> exact absurd h1 (by decide)
    · subst hR
      wp_pures
      try (wp_if_false; wp_pures)
      wp_apply (hProtoNew (-32600) [0x42, 0x61, 0x64, 0x20, 0x52, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x3A, 0x20, 0x4A, 0x53, 0x4F, 0x4E, 0x2D, 0x52, 0x50, 0x43, 0x20, 0x62, 0x61, 0x74, 0x63, 0x68, 0x65, 0x73, 0x20, 0x61, 0x72, 0x65, 0x20, 0x6E, 0x6F, 0x74, 0x20, 0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64, 0x20, 0x62, 0x79, 0x20, 0x74, 0x68, 0x69, 0x73, 0x20, 0x65, 0x6E, 0x64, 0x70, 0x6F, 0x69, 0x6E, 0x74] il_val(undefined) Unknown.undefined)
        $$ [] with %errVal ⟨-, %hCode, %hMsg, %hData, %hNN, %hNU⟩
      · isplit
        · iunfold unknownAt; ipureintro; rfl
        · ipureintro; trivial
      wp_pures
      have hRungValid : InboundValidationRung.valid [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65] := by
        unfold InboundValidationRung.valid; right; left; rfl
      wp_apply (rejection.wp_core boundary hContract p
        [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65]
        [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x6F, 0x6E, 0x6C, 0x79, 0x2D, 0x62, 0x61, 0x74, 0x63, 0x68, 0x2D, 0x6E, 0x6F, 0x74, 0x2D, 0x73, 0x75, 0x70, 0x70, 0x6F, 0x72, 0x74, 0x65, 0x64]
        400 errVal true) $$ [] with %rejOut HrejOut
      · ipureintro; exact ⟨hRungValid, hNN, hNU⟩
      icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hFalse⟩)
      · wp_pures; imodintro; iapply Hpost; ileft
        iexists rejVal, (some rejModel)
        isplitr; · ipureintro; rfl
        isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
        · iunfold InboundLegacyRoute.own; isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
          · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
            iframe; ipureintro; unfold InboundLegacyRouteReason.valid; right; right; right; right; left; rfl
          · ipureintro; rfl
        isplitl [Harr]; · iexact Harr
        isplitl [HrejOwn]; · simp only [nullable_some]; iexact HrejOwn
        ipureintro
        dsimp only [modernOnlyStrictRejection.ensures, McpInboundClassification.Intent.modernOnlyStrictRules] at *
        dsimp only [rejection.ensures] at hRejEns
        rw [hRejEns, hCode]
        refine ⟨fun h => absurd h (by decide), fun _ => ⟨_, _, _, _, _, rfl⟩, fun h => absurd h (by decide), fun h => ?_⟩
        rcases h with h1 | h1 <;> exact absurd h1 (by decide)
      · exact False.elim hFalse
    · subst hR
      wp_pures
      try (wp_if_false; wp_pures)
      wp_apply (hProtoNew (-32600) [0x42, 0x61, 0x64, 0x20, 0x52, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x3A, 0x20, 0x4A, 0x53, 0x4F, 0x4E, 0x2D, 0x52, 0x50, 0x43, 0x20, 0x72, 0x65, 0x73, 0x70, 0x6F, 0x6E, 0x73, 0x65, 0x73, 0x20, 0x63, 0x61, 0x6E, 0x6E, 0x6F, 0x74, 0x20, 0x62, 0x65, 0x20, 0x70, 0x6F, 0x73, 0x74, 0x65, 0x64, 0x20, 0x74, 0x6F, 0x20, 0x74, 0x68, 0x69, 0x73, 0x20, 0x65, 0x6E, 0x64, 0x70, 0x6F, 0x69, 0x6E, 0x74] il_val(undefined) Unknown.undefined)
        $$ [] with %errVal ⟨-, %hCode, %hMsg, %hData, %hNN, %hNU⟩
      · isplit
        · iunfold unknownAt; ipureintro; rfl
        · ipureintro; trivial
      wp_pures
      have hRungValid : InboundValidationRung.valid [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65] := by
        unfold InboundValidationRung.valid; right; left; rfl
      wp_apply (rejection.wp_core boundary hContract p
        [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65]
        [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x6F, 0x6E, 0x6C, 0x79, 0x2D, 0x72, 0x65, 0x73, 0x70, 0x6F, 0x6E, 0x73, 0x65, 0x2D, 0x70, 0x6F, 0x73, 0x74]
        400 errVal true) $$ [] with %rejOut HrejOut
      · ipureintro; exact ⟨hRungValid, hNN, hNU⟩
      icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hFalse⟩)
      · wp_pures; imodintro; iapply Hpost; ileft
        iexists rejVal, (some rejModel)
        isplitr; · ipureintro; rfl
        isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
        · iunfold InboundLegacyRoute.own; isplitl [HidRoute HkindCell HreasonCell HreqVerCell]
          · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
            iframe; ipureintro; unfold InboundLegacyRouteReason.valid; right; right; right; right; right; rfl
          · ipureintro; rfl
        isplitl [Harr]; · iexact Harr
        isplitl [HrejOwn]; · simp only [nullable_some]; iexact HrejOwn
        ipureintro
        dsimp only [modernOnlyStrictRejection.ensures, McpInboundClassification.Intent.modernOnlyStrictRules] at *
        dsimp only [rejection.ensures] at hRejEns
        rw [hRejEns, hCode]
        refine ⟨fun h => absurd h (by decide), fun _ => ⟨_, _, _, _, _, rfl⟩, fun h => absurd h (by decide), fun h => ?_⟩
        rcases h with h1 | h1 <;> exact absurd h1 (by decide)
      · exact False.elim hFalse

theorem modernOnlyStrictRejection.wp_proof (_wp_rejection : rejection.spec (GF := GF))
    (_h_ProtocolError_new : src.types.errors.ProtocolError.new.spec (GF := GF))
    (_h_UnsupportedProtocolVersionError_new : src.types.errors.UnsupportedProtocolVersionError.new.spec (GF := GF)) :
    modernOnlyStrictRejection.spec (GF := GF) :=
  modernOnlyStrictRejection.wp_core

end

end McpInboundClassification.src.shared.inboundClassification
