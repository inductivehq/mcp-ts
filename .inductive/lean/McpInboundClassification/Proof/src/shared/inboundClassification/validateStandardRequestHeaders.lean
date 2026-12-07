import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.validateStandardRequestHeaders
import McpInboundClassification.Spec.src.shared.inboundClassification.mcpNameSource
import McpInboundClassification.Spec.src.shared.inboundClassification.stripHttpOws
import McpInboundClassification.Spec.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Proof.src.shared.inboundClassification.stripHttpOws
import McpInboundClassification.Proof.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject
import McpInboundClassification.Spec.src.shared.mcpParamHeaders.decodeMcpParamValue

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

private theorem validateStandardRequestHeaders_crossCheck
    (boundary : McpInboundClassification.Intent.InboundBoundary)
    (hContract : McpInboundClassification.Intent.InboundContract (GF := GF) boundary)
    (permission : Perm) (cell header body : List UInt16) :
    {{ True }}
      il(&crossCheckMismatch #(.str16 cell) #(.str16 header) #(.str16 body) utf16("standard-header-validation"))
    {{ (res₁ : Val), RET res₁;
       ((∃ (ret₁ : Val) (retM₁ : InboundLadderRejection.Model), ⌜res₁ = il_val(injl(&ret₁))⌝ ∗
        InboundLadderRejection.own (GF := GF) permission ret₁ retM₁ ∗
        ⌜McpInboundClassification.Intent.RejectsWith retM₁ 400 (-32020)⌝) ∨
       (∃ (thrown : Val), ⌜res₁ = il_val(injr(&thrown))⌝ ∗ False)) }} := by
  have hRung : ∀ x, some [0x73, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x72, 0x64, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x61, 0x74, 0x69, 0x6F, 0x6E] = some x → InboundValidationRung.valid x := by
    intro x hx; cases hx; unfold InboundValidationRung.valid; simp
  iintro %Φ - HΦ
  have hCC := crossCheckMismatch.wp_core boundary hContract permission cell header body
    (some [0x73, 0x74, 0x61, 0x6E, 0x64, 0x61, 0x72, 0x64, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x61, 0x74, 0x69, 0x6F, 0x6E])
  simp only [optionVal] at hCC
  wp_apply (hCC) $$ []
  · ipureintro; exact ⟨hRung, True.intro⟩
  iintro %res₁ Hres₁
  iapply HΦ
  icases Hres₁ with (⟨%ret₁, %retM₁, %hr, Hown, %hens⟩ | ⟨%thrown, %hr, %hthrows⟩)
  · ileft; iexists ret₁, retM₁; isplitr; · ipureintro; exact hr
    isplitl [Hown]; · iexact Hown
    ipureintro; exact hens
  · exact False.elim hthrows

theorem validateStandardRequestHeaders.wp_core
    (wp_mcpNameSource : mcpNameSource.spec (GF := GF))
    (wp_stripHttpOws : stripHttpOws.spec (GF := GF)) :
    validateStandardRequestHeaders.spec (GF := GF) := by
  intro boundary hContract permission request request₀ route route₀
  have ⟨_, _, _, _, _, _, _, hDecodeParam, _, _, _, _, _, _, _, _⟩ := hContract
  iintro %post ⟨Hreq, Hroute, -⟩ Hpost
  iunfold InboundModernRoute.own at Hroute
  icases Hroute with ⟨Hout, %hModRoute⟩
  cases route₀ with
  | legacy _ _ => exact False.elim hModRoute
  | reject _ _ _ _ _ _ _ => exact False.elim hModRoute
  | modern_notification message cls =>
    iunfold InboundClassificationOutcome.own at Hout
    icases Hout with ⟨%routeLoc, %rfl, HidRoute, Hkind, HmsgKind, ⟨%wMsg, HmsgField, HmsgOwn⟩, ⟨%wCls, HclsField, HclsOwn⟩⟩
    wp_rec
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    imodintro; iapply Hpost; ileft
    iexists il_val(undefined), none
    isplitr; · ipureintro; rfl
    isplitl [Hreq]; · iexact Hreq
    isplitl [HidRoute Hkind HmsgKind HmsgField HmsgOwn HclsField HclsOwn]
    · iunfold InboundModernRoute.own
      isplitl [HidRoute Hkind HmsgKind HmsgField HmsgOwn HclsField HclsOwn]
      · iunfold InboundClassificationOutcome.own
        iexists routeLoc; isplitr; · ipureintro; rfl
        iframe
      · ipureintro; trivial
    isplitr; · simp only [nullable_none]; itrivial
    ipureintro; simp [McpInboundClassification.Intent.standardHeaderRules]
  | modern_request message cls =>
    iunfold InboundClassificationOutcome.own at Hout
    icases Hout with ⟨%routeLoc, %rfl, HidRoute, Hkind, HmsgKind, ⟨%wMsg, HmsgField, HmsgOwn⟩, ⟨%wCls, HclsField, #HclsOwn⟩⟩
    iunfold src.types.types.JSONRPCRequest.own at HmsgOwn
    icases HmsgOwn with ⟨#HmsgUnk, %hMsgShape⟩
    rcases hMsgShape with ⟨entries, hMsgEq, ⟨methVal, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
    subst hMsgEq
    have hReq : McpInboundClassification.Intent.UnknownNoForeign (Unknown.object entries) :=
      src.shared.envelope.UnknownNoForeign.of_noForeign hId.2
    ihave #HmsgCopy := HmsgUnk
    iunfold unknownAt at HmsgCopy
    icases HmsgCopy with ⟨%msgLoc, %msgVals, ⟨%rfl, %hMsgKeys⟩, -, -⟩
    iunfold InboundHttpRequest.own at Hreq
    icases Hreq with ⟨%reqLoc, %rfl, HidReq, HhttpMethod, HpvHdr, HmmHdr, HmnHdr, ⟨%wBody, HbodyField, HbodyUnk⟩⟩
    have hMethNotProto : ([0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] : List UInt16) ∉ objectPrototypeKeys := by decide
    have hParamsNotProto : ([0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] : List UInt16) ∉ objectPrototypeKeys := by decide
    -- Macro helper pattern to reconstruct InboundHttpRequest.own + InboundModernRoute.own
    wp_rec
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    try wp_if_false
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures
    have hGetMethHex : (Unknown.object entries).get [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] = .string methStr := by
      simp [Unknown.get, hMethLook]
    have hGetMeth : (Unknown.object entries).get (utf16 "method") = .string methStr := by
      simp [Unknown.get]; rw [show utf16 "method" = [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] by decide, hMethLook]; rfl
    wp_apply (wp_unknownGet_eq (v := il_val(#(.loc msgLoc))) (es := entries) (k := [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64])
        hGetMethHex (Or.inr hMethNotProto)) $$ [] with %gotMethod ⟨-, #HgotMethod⟩
    · iexact HmsgUnk
    iunfold unknownAt at HgotMethod; icases HgotMethod with %rfl
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    cases hPV : request₀.protocolVersionHeader with
    | none =>
      isimp only [hPV, optionVal] at HpvHdr
      simp only [optionVal]
      wp_pures; (try wp_if_true); wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      ihave #HclsCopy := HclsOwn
      iunfold src.types.types.MessageClassification.own at HclsCopy
      icases HclsCopy with ⟨%clsLoc, %rfl, _, _, _, HclsRev⟩
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      cases hClsRev : cls.revision with
      | none =>
        isimp only [hClsRev, optionVal] at HclsRev
        wp_pures; (try wp_if_true); wp_pures
        wp_apply (validateStandardRequestHeaders_crossCheck boundary hContract permission
          [0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67]
          _ _) $$ [] with %rejOut HrejOut
        · itrivial
        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists rejVal, (some rejModel)
          isplitr; · ipureintro; rfl
          isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
          · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
            simp only [hPV, optionVal]; iframe
          isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
          · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
            · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
              isplitl [HidRoute]; · iexact HidRoute
              isplitl [Hkind]; · iexact Hkind
              isplitl [HmsgKind]; · iexact HmsgKind
              isplitl [HmsgField]
              · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
              · iexists il_val(#(.loc clsLoc))
                isplitl [HclsField]
                · iexact HclsField
                · iexact HclsOwn
            · ipureintro; trivial
          isplitl [HrejOwn]
          · simp only [nullable_some]; iexact HrejOwn
          ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV]
          refine ⟨fun _ => ?_, fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
          rcases hRejWith with ⟨rung, cell, msg, data, settled, rfl⟩
          exact ⟨rung, cell, msg, data, settled, rfl⟩
        · exact False.elim hRejThrows
      | some clsRev =>
        isimp only [hClsRev, optionVal] at HclsRev
        simp only [optionVal]
        wp_pures; (try wp_if_false); wp_pures
        wp_apply (validateStandardRequestHeaders_crossCheck boundary hContract permission
          [0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67]
          _ _) $$ [] with %rejOut HrejOut
        · itrivial
        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists rejVal, (some rejModel)
          isplitr; · ipureintro; rfl
          isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
          · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
            simp only [hPV, optionVal]; iframe
          isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
          · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
            · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
              isplitl [HidRoute]; · iexact HidRoute
              isplitl [Hkind]; · iexact Hkind
              isplitl [HmsgKind]; · iexact HmsgKind
              isplitl [HmsgField]
              · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
              · iexists il_val(#(.loc clsLoc))
                isplitl [HclsField]
                · iexact HclsField
                · iexact HclsOwn
            · ipureintro; trivial
          isplitl [HrejOwn]
          · simp only [nullable_some]; iexact HrejOwn
          ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV]
          refine ⟨fun _ => ?_, fun h => False.elim (h rfl), fun h => False.elim (h rfl)⟩
          rcases hRejWith with ⟨rung, cell, msg, data, settled, rfl⟩
          exact ⟨rung, cell, msg, data, settled, rfl⟩
        · exact False.elim hRejThrows
    | some pvStr =>
      isimp only [hPV, optionVal] at HpvHdr
      simp only [optionVal]
      wp_pures; (try wp_if_false); wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      cases hMM : request₀.mcpMethodHeader with
      | none =>
        isimp only [hMM, optionVal] at HmmHdr
        wp_pures; (try wp_if_true); wp_pures
        wp_apply (validateStandardRequestHeaders_crossCheck boundary hContract permission
          [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67]
          _ _) $$ [] with %rejOut HrejOut
        · itrivial
        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists rejVal, (some rejModel)
          isplitr; · ipureintro; rfl
          isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
          · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
            simp only [hPV, hMM, optionVal]; iframe
          isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
          · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
            · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
              isplitl [HidRoute]; · iexact HidRoute
              isplitl [Hkind]; · iexact Hkind
              isplitl [HmsgKind]; · iexact HmsgKind
              isplitl [HmsgField]
              · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
              · iexists wCls
                isplitl [HclsField]
                · iexact HclsField
                · iexact HclsOwn
            · ipureintro; trivial
          isplitl [HrejOwn]
          · simp only [nullable_some]; iexact HrejOwn
          ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV, hMM]
          refine ⟨?_, ?_, ?_⟩
          · intro h; cases h
          · intro _ _; rcases hRejWith with ⟨rung, cell, msg, data, settled, rfl⟩; exact ⟨rung, cell, msg, data, settled, rfl⟩
          · intro _ h; exact False.elim (h rfl)
        · exact False.elim hRejThrows
      | some mmStr =>
        isimp only [hMM, optionVal] at HmmHdr
        wp_pures; (try wp_if_false); wp_pures
        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
        wp_pures; wp_load; wp_pures
        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
        wp_pures
        wp_apply (wp_unknownGet (v := il_val(#(.loc msgLoc))) (es := entries) (k := [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73]) (Or.inr hParamsNotProto))
            $$ [] with %paramsVal ⟨-, #HparamsAt⟩
        · iexact HmsgUnk
        wp_pures
        let paramsModel := (Unknown.object entries).get [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73]
        have hParamsNF : McpInboundClassification.Intent.UnknownNoForeign paramsModel :=
          src.shared.envelope.UnknownNoForeign.get hReq [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73]
        wp_apply (wp_mcpNameSource .frozen methStr paramsVal paramsModel) $$ [] with %srcOut HsrcOut
        · isplit
          · iexact HparamsAt
          · ipureintro; exact hParamsNF
        icases HsrcOut with (⟨%srcVal, %srcOpt, %rfl, -, HsrcNullable, %hSrcEns⟩ | ⟨%thrown, %rfl, -, %hSrcThrows⟩)
        · cases srcOpt with
          | none =>
            isimp only [nullable_none] at HsrcNullable
            icases HsrcNullable with %rfl
            wp_pures; imodintro; iapply Hpost; ileft
            iexists il_val(undefined), none
            isplitr; · ipureintro; rfl
            isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
            · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
              simp only [hPV, hMM, optionVal]; iframe
            isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
            · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
              · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
                isplitl [HidRoute]; · iexact HidRoute
                isplitl [Hkind]; · iexact Hkind
                isplitl [HmsgKind]; · iexact HmsgKind
                isplitl [HmsgField]
                · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                  iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                  ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                · iexists wCls
                  isplitl [HclsField]
                  · iexact HclsField
                  · iexact HclsOwn
              · ipureintro; trivial
            isplitr; · simp only [nullable_none]; itrivial
            ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV, hMM]
            constructor
            · intro h; cases h
            constructor
            · intro _ h; cases h
            intro _ _ method hMethGet
            have hEqM : method = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
            subst hEqM
            refine ⟨fun _ => trivial, fun field hField => ?_⟩
            exfalso; have hSome := hSrcEns.2 field hField; cases hSome
          | some srcModel =>
            isimp only [nullable_some] at HsrcNullable
            iunfold mcpNameSource.ret.own at HsrcNullable
            icases HsrcNullable with ⟨%srcLoc, %rfl, _, Hsf, %hSfValid, Hbv⟩
            wp_pures
            wp_apply wp_checkReference_loc $$ [] with -; · itrivial
            wp_pures; wp_load; wp_load; wp_pures
            wp_apply wp_checkReference_loc $$ [] with -; · itrivial
            wp_pures; wp_load; wp_pures
            cases hMN : request₀.mcpNameHeader with
            | none =>
              isimp only [hMN, optionVal] at HmnHdr
              simp only [optionVal]
              wp_pures; (try wp_if_true); wp_pures
              cases hBV : srcModel.value with
              | none =>
                isimp only [hBV, optionVal] at Hbv
                wp_pures; (try wp_if_true); wp_pures; imodintro; iapply Hpost; ileft
                iexists il_val(undefined), none
                isplitr; · ipureintro; rfl
                isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
                · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                  simp only [hPV, hMM, hMN, optionVal]; iframe
                isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                  · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
                    isplitl [HidRoute]; · iexact HidRoute
                    isplitl [Hkind]; · iexact Hkind
                    isplitl [HmsgKind]; · iexact HmsgKind
                    isplitl [HmsgField]
                    · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                      iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                      ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                    · iexists wCls
                      isplitl [HclsField]
                      · iexact HclsField
                      · iexact HclsOwn
                  · ipureintro; trivial
                isplitr; · simp only [nullable_none]; itrivial
                ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV, hMM, hMN]
                constructor
                · intro h; cases h
                constructor
                · intro _ h; cases h
                intro _ _ method hMethGet
                have hEqM : method = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
                subst hEqM
                have hSrcExists : ∃ f, McpInboundClassification.Intent.McpNameSourceField method f := Classical.byContradiction fun hNot => by have hNone := hSrcEns.1 hNot; cases hNone
                refine ⟨fun hNot => False.elim (hNot hSrcExists), fun field hField => ?_⟩
                · have hSome := hSrcEns.2 field hField
                  have hSrcVal : srcModel.value = McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field := by
                    have h := Option.some.inj hSome
                    dsimp only at h
                    have h1 : srcModel.value = McpInboundClassification.Intent.paramString paramsModel field := congrArg mcpNameSource.ret.Model.value h
                    rw [show utf16 "params" = [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] by decide]
                    exact h1
                  have hParam : McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field = none := by rw [← hSrcVal, hBV]
                  simp only [hParam]
                  refine ⟨fun _ => ⟨fun hNe => False.elim (hNe rfl), fun _ => trivial⟩, fun trimmed ⟨raw, hSomeRaw, _⟩ => by cases hSomeRaw⟩
              | some bvStr =>
                isimp only [hBV, optionVal] at Hbv
                wp_pures; (try wp_if_false); wp_pures
                wp_apply (validateStandardRequestHeaders_crossCheck boundary hContract permission
                  [0x6E, 0x61, 0x6D, 0x65, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67]
                  _ _) $$ [] with %rejOut HrejOut
                · itrivial
                icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
                · wp_pures; imodintro; iapply Hpost; ileft
                  iexists rejVal, (some rejModel)
                  isplitr; · ipureintro; rfl
                  isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
                  · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                    simp only [hPV, hMM, hMN, optionVal]; iframe
                  isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                  · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                    · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
                      isplitl [HidRoute]; · iexact HidRoute
                      isplitl [Hkind]; · iexact Hkind
                      isplitl [HmsgKind]; · iexact HmsgKind
                      isplitl [HmsgField]
                      · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                        iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                        ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                      · iexists wCls
                        isplitl [HclsField]
                        · iexact HclsField
                        · iexact HclsOwn
                    · ipureintro; trivial
                  isplitl [HrejOwn]
                  · simp only [nullable_some]; iexact HrejOwn
                  ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV, hMM, hMN]
                  constructor
                  · intro h; cases h
                  constructor
                  · intro _ h; cases h
                  intro _ _ method hMethGet
                  have hEqM : method = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
                  subst hEqM
                  have hSrcExists : ∃ f, McpInboundClassification.Intent.McpNameSourceField method f := Classical.byContradiction fun hNot => by have hNone := hSrcEns.1 hNot; cases hNone
                  refine ⟨fun hNot => False.elim (hNot hSrcExists), fun field hField => ?_⟩
                  have hSome := hSrcEns.2 field hField
                  have hSrcVal : srcModel.value = McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field := by
                    have h := Option.some.inj hSome
                    dsimp only at h
                    have h1 : srcModel.value = McpInboundClassification.Intent.paramString paramsModel field := congrArg mcpNameSource.ret.Model.value h
                    rw [show utf16 "params" = [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] by decide]
                    exact h1
                  have hParam : McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field = some bvStr := by rw [← hSrcVal, hBV]
                  simp only [hParam]
                  refine ⟨fun _ => ⟨fun _ => by rcases hRejWith with ⟨rung, cell, msg, data, settled, rfl⟩; exact ⟨rung, cell, msg, data, settled, rfl⟩, fun h => by cases h⟩, fun trimmed ⟨raw, hSomeRaw, _⟩ => by cases hSomeRaw⟩
                · exact False.elim hRejThrows
            | some mnStr =>
              isimp only [hMN, optionVal] at HmnHdr
              simp only [optionVal]
              wp_pures; (try wp_if_false); wp_pures
              wp_apply wp_checkReference_loc $$ [] with -; · itrivial
              wp_pures; wp_load; wp_pures
              wp_apply (wp_stripHttpOws mnStr) $$ [] with %owsOut HowsOut
              · ipureintro; trivial
              icases HowsOut with (⟨%normStr, %rfl, %hOws⟩ | ⟨%thrown, %rfl, %hOwsThrows⟩)
              · wp_pures
                wp_apply (hDecodeParam normStr) $$ [] with %decOpt %hDecEq
                · ipureintro; trivial
                cases decOpt with
                | none =>
                  wp_pures; (try wp_if_true); wp_pures
                  wp_apply (validateStandardRequestHeaders_crossCheck boundary hContract permission
                    [0x6E, 0x61, 0x6D, 0x65, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x2D, 0x65, 0x6E, 0x63, 0x6F, 0x64, 0x69, 0x6E, 0x67]
                    normStr _) $$ [] with %rejOut HrejOut
                  · itrivial
                  icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
                  · wp_pures; imodintro; iapply Hpost; ileft
                    iexists rejVal, (some rejModel)
                    isplitr; · ipureintro; rfl
                    isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
                    · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                      simp only [hPV, hMM, hMN, optionVal]; iframe
                    isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                    · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                      · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
                        isplitl [HidRoute]; · iexact HidRoute
                        isplitl [Hkind]; · iexact Hkind
                        isplitl [HmsgKind]; · iexact HmsgKind
                        isplitl [HmsgField]
                        · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                          iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                          ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                        · iexists wCls
                          isplitl [HclsField]
                          · iexact HclsField
                          · iexact HclsOwn
                      · ipureintro; trivial
                    isplitl [HrejOwn]
                    · simp only [nullable_some]; iexact HrejOwn
                    ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV, hMM, hMN]
                    constructor
                    · intro h; cases h
                    constructor
                    · intro _ h; cases h
                    intro _ _ method hMethGet
                    have hEqM : method = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
                    subst hEqM
                    have hSrcExists : ∃ f, McpInboundClassification.Intent.McpNameSourceField method f := Classical.byContradiction fun hNot => by have hNone := hSrcEns.1 hNot; cases hNone
                    refine ⟨fun hNot => False.elim (hNot hSrcExists), fun field hField => ?_⟩
                    constructor
                    · intro h; cases h
                    intro trimmed ⟨raw, hSomeRaw, hTrimRaw⟩
                    cases hSomeRaw
                    have hEqT : trimmed = normStr := OwsTrimmed.unique hTrimRaw hOws
                    subst hEqT
                    refine ⟨fun _ => by rcases hRejWith with ⟨rung, cell, msg, data, settled, rfl⟩; exact ⟨rung, cell, msg, data, settled, rfl⟩, fun dec hDecSome => by rw [← hDecEq] at hDecSome; cases hDecSome⟩
                  · exact False.elim hRejThrows
                | some decoded =>
                  wp_pures; (try wp_if_false); wp_pures
                  cases hBV : srcModel.value with
                  | none =>
                    isimp only [hBV, optionVal] at Hbv
                    wp_pures; (try wp_if_true); wp_pures; imodintro; iapply Hpost; ileft
                    iexists il_val(undefined), none
                    isplitr; · ipureintro; rfl
                    isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
                    · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                      simp only [hPV, hMM, hMN, optionVal]; iframe
                    isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                    · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                      · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
                        isplitl [HidRoute]; · iexact HidRoute
                        isplitl [Hkind]; · iexact Hkind
                        isplitl [HmsgKind]; · iexact HmsgKind
                        isplitl [HmsgField]
                        · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                          iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                          ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                        · iexists wCls
                          isplitl [HclsField]
                          · iexact HclsField
                          · iexact HclsOwn
                      · ipureintro; trivial
                    isplitr; · simp only [nullable_none]; itrivial
                    ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV, hMM, hMN]
                    constructor
                    · intro h; cases h
                    constructor
                    · intro _ h; cases h
                    intro _ _ method hMethGet
                    have hEqM : method = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
                    subst hEqM
                    have hSrcExists : ∃ f, McpInboundClassification.Intent.McpNameSourceField method f := Classical.byContradiction fun hNot => by have hNone := hSrcEns.1 hNot; cases hNone
                    refine ⟨fun hNot => False.elim (hNot hSrcExists), fun field hField => ?_⟩
                    have hSome := hSrcEns.2 field hField
                    have hSrcVal : srcModel.value = McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field := by
                      have h := Option.some.inj hSome
                      dsimp only at h
                      have h1 : srcModel.value = McpInboundClassification.Intent.paramString paramsModel field := congrArg mcpNameSource.ret.Model.value h
                      rw [show utf16 "params" = [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] by decide]
                      exact h1
                    have hParam : McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field = none := by rw [← hSrcVal, hBV]
                    constructor
                    · intro h; cases h
                    intro trimmed ⟨raw, hSomeRaw, hTrimRaw⟩
                    cases hSomeRaw
                    have hEqT : trimmed = normStr := OwsTrimmed.unique hTrimRaw hOws
                    subst hEqT
                    constructor
                    · intro hNone; rw [← hDecEq] at hNone; cases hNone
                    intro dec hDecSome
                    rw [← hDecEq] at hDecSome; cases hDecSome
                    simp only [hParam]
                    constructor; · intro bv h; cases h
                    intro _; trivial
                  | some bvStr =>
                    isimp only [hBV, optionVal] at Hbv
                    wp_pures; (try wp_if_false); wp_pures
                    by_cases hMatch : decoded = bvStr
                    · subst hMatch
                      rw [show decide ((decoded : List UInt16) = decoded) = true by simp]
                      wp_pures; (try wp_if_true); wp_pures; imodintro; iapply Hpost; ileft
                      iexists il_val(undefined), none
                      isplitr; · ipureintro; rfl
                      isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
                      · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                        simp only [hPV, hMM, hMN, optionVal]; iframe
                      isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                      · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                        · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
                          isplitl [HidRoute]; · iexact HidRoute
                          isplitl [Hkind]; · iexact Hkind
                          isplitl [HmsgKind]; · iexact HmsgKind
                          isplitl [HmsgField]
                          · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                            iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                            ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                          · iexists wCls
                            isplitl [HclsField]
                            · iexact HclsField
                            · iexact HclsOwn
                        · ipureintro; trivial
                      isplitr; · simp only [nullable_none]; itrivial
                      ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV, hMM, hMN]
                      constructor
                      · intro h; cases h
                      constructor
                      · intro _ h; cases h
                      intro _ _ method hMethGet
                      have hEqM : method = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
                      subst hEqM
                      have hSrcExists : ∃ f, McpInboundClassification.Intent.McpNameSourceField method f := Classical.byContradiction fun hNot => by have hNone := hSrcEns.1 hNot; cases hNone
                      refine ⟨fun hNot => False.elim (hNot hSrcExists), fun field hField => ?_⟩
                      have hSome := hSrcEns.2 field hField
                      have hSrcVal : srcModel.value = McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field := by
                        have h := Option.some.inj hSome
                        dsimp only at h
                        have h1 : srcModel.value = McpInboundClassification.Intent.paramString paramsModel field := congrArg mcpNameSource.ret.Model.value h
                        rw [show utf16 "params" = [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] by decide]
                        exact h1
                      have hParam : McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field = some decoded := by rw [← hSrcVal, hBV]
                      constructor
                      · intro h; cases h
                      intro trimmed ⟨raw, hSomeRaw, hTrimRaw⟩
                      cases hSomeRaw
                      have hEqT : trimmed = normStr := OwsTrimmed.unique hTrimRaw hOws
                      subst hEqT
                      constructor
                      · intro hNone; rw [← hDecEq] at hNone; cases hNone
                      intro dec hDecSome
                      rw [← hDecEq] at hDecSome; cases hDecSome
                      simp only [hParam]
                      constructor; · intro bv h hNe; cases h; exact False.elim (hNe rfl)
                      intro _; trivial
                    · rw [show decide (decoded = bvStr) = false by simp [hMatch]]
                      wp_pures; (try wp_if_false); wp_pures
                      wp_apply (validateStandardRequestHeaders_crossCheck boundary hContract permission
                        [0x6E, 0x61, 0x6D, 0x65, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x6D, 0x69, 0x73, 0x6D, 0x61, 0x74, 0x63, 0x68]
                        normStr _) $$ [] with %rejOut HrejOut
                      · itrivial
                      icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
                      · wp_pures; imodintro; iapply Hpost; ileft
                        iexists rejVal, (some rejModel)
                        isplitr; · ipureintro; rfl
                        isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyUnk]
                        · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                          simp only [hPV, hMM, hMN, optionVal]; iframe
                        isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                        · iunfold InboundModernRoute.own; isplitl [HidRoute Hkind HmsgKind HmsgField HclsField]
                          · iunfold InboundClassificationOutcome.own; iexists routeLoc; isplitr; · ipureintro; rfl
                            isplitl [HidRoute]; · iexact HidRoute
                            isplitl [Hkind]; · iexact Hkind
                            isplitl [HmsgKind]; · iexact HmsgKind
                            isplitl [HmsgField]
                            · iexists il_val(#(.loc msgLoc)); isplitl [HmsgField]; · iexact HmsgField
                              iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HmsgUnk
                              ipureintro; exact ⟨entries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                            · iexists wCls
                              isplitl [HclsField]
                              · iexact HclsField
                              · iexact HclsOwn
                          · ipureintro; trivial
                        isplitl [HrejOwn]
                        · simp only [nullable_some]; iexact HrejOwn
                        ipureintro; unfold validateStandardRequestHeaders.ensures McpInboundClassification.Intent.standardHeaderRules; dsimp only; simp only [hPV, hMM, hMN]
                        constructor
                        · intro h; cases h
                        constructor
                        · intro _ h; cases h
                        intro _ _ method hMethGet
                        have hEqM : method = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
                        subst hEqM
                        have hSrcExists : ∃ f, McpInboundClassification.Intent.McpNameSourceField method f := Classical.byContradiction fun hNot => by have hNone := hSrcEns.1 hNot; cases hNone
                        refine ⟨fun hNot => False.elim (hNot hSrcExists), fun field hField => ?_⟩
                        have hSome := hSrcEns.2 field hField
                        have hSrcVal : srcModel.value = McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field := by
                          have h := Option.some.inj hSome
                          dsimp only at h
                          have h1 : srcModel.value = McpInboundClassification.Intent.paramString paramsModel field := congrArg mcpNameSource.ret.Model.value h
                          rw [show utf16 "params" = [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] by decide]
                          exact h1
                        have hParam : McpInboundClassification.Intent.paramString ((Unknown.object entries).get (utf16 "params")) field = some bvStr := by rw [← hSrcVal, hBV]
                        constructor
                        · intro h; cases h
                        intro trimmed ⟨raw, hSomeRaw, hTrimRaw⟩
                        cases hSomeRaw
                        have hEqT : trimmed = normStr := OwsTrimmed.unique hTrimRaw hOws
                        subst hEqT
                        constructor
                        · intro hNone; rw [← hDecEq] at hNone; cases hNone
                        intro dec hDecSome
                        rw [← hDecEq] at hDecSome; cases hDecSome
                        simp only [hParam]
                        constructor
                        · intro bv h _
                          rcases hRejWith with ⟨rung, cell, msg, data, settled, rfl⟩
                          exact ⟨rung, cell, msg, data, settled, rfl⟩
                        · intro hOr; exfalso; rcases hOr with h | h <;> cases h; exact hMatch rfl
                      · exact False.elim hRejThrows
              · exact False.elim hOwsThrows
        · exact False.elim hSrcThrows

theorem validateStandardRequestHeaders.wp_proof
    (_wp_crossCheckMismatch : crossCheckMismatch.spec (GF := GF))
    (wp_mcpNameSource : mcpNameSource.spec (GF := GF))
    (wp_stripHttpOws : stripHttpOws.spec (GF := GF))
    (_h_decode : src.shared.mcpParamHeaders.decodeMcpParamValue.spec (GF := GF)) :
    validateStandardRequestHeaders.spec (GF := GF) :=
  validateStandardRequestHeaders.wp_core wp_mcpNameSource wp_stripHttpOws

end

end McpInboundClassification.src.shared.inboundClassification
