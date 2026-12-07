import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyHttpError
import McpProbeClassifier.Triple.«core-internal».errors.sdkErrors.SdkHttpError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».errors.sdkErrors.SdkHttpError.new
import McpProbeClassifier.Spec.src.client.probeClassifier.parseJsonRpcErrorBody
import McpProbeClassifier.Proof.src.client.probeClassifier.parseJsonRpcErrorBody
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyRpcError
import McpProbeClassifier.Proof.src.client.probeClassifier.classifyRpcError

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyHttpError.wp_core :
    classifyHttpError.spec (GF := GF) := by
  intro discoverBoundary hContract permission outcome outcomeModel context contextModel
  have ⟨_, _, _, _, _, _, _, _, _, _, hSdkHttpErrorNew, _⟩ := hContract
  have hSdkFun : ∀ (code msg : List UInt16) (dataLoc : Loc) (data₀ : «core-internal».errors.sdkErrors.SdkHttpErrorData.Model),
      {{ ⌜«core-internal».errors.sdkErrors.SdkErrorCode.valid code⌝ ∗
          «core-internal».errors.sdkErrors.SdkHttpErrorData.own (GF := GF) .exclusive il_val(#(.loc dataLoc)) data₀ ∗ True }}
        il(v(&«core-internal».errors.sdkErrors.SdkHttpError.new) #(.str16 code) #(.str16 msg) #(.loc dataLoc) undefined)
      {{ (data₁ : «core-internal».errors.sdkErrors.SdkHttpErrorData.Model) (ret₁ : Val), RET ret₁;
         «core-internal».errors.sdkErrors.SdkHttpErrorData.own (GF := GF) .exclusive il_val(#(.loc dataLoc)) data₁ ∗ True }} := by
    intro code msg dLoc data₀
    have h := hSdkHttpErrorNew code msg il_val(#(.loc dLoc)) data₀ none
    simpa only [optionVal] using h
  iintro %post ⟨Houtcome, Hcontext, -⟩ Hpost
  unfold classifyHttpError.outcome.own ProbeClassifierContext.own objId
  icases Houtcome with ⟨%outLoc, %rfl, HidOut, HstatusOut, HbodyOut, HstatusTextOut⟩
  icases Hcontext with ⟨%ctxLoc, %rfl, HidCtx, ⟨%cliLoc, HcliField, #HcliArr⟩, HreqVer, Hfallback, Henv, %hEnvValid, Htrans, %hTransValid⟩
  wp_rec
  wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures
  wp_load
  wp_pures
  by_cases hAuth401 : outcomeModel.status = 401
  · rw [show decide (outcomeModel.status = 401) = true by simp [hAuth401]]
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    rw [show decide (outcomeModel.status = 403) = false by simp [hAuth401]]
    wp_pures; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩; · itrivial
    wp_pures; wp_store; wp_pures
    wp_apply wp_allocObj _ (by decide) $$ [] with %dataLoc HdataCells
    · itrivial
    simp only [fieldCells]
    icases HdataCells with ⟨HidData, HstCell, HstTextCell, HtextCell, -⟩
    wp_pures; wp_store; wp_store; wp_store; wp_pures
    have hDataToPerm := «core-internal».errors.sdkErrors.SdkHttpErrorData.toPermCells (GF := GF) (p := .exclusive) (l := dataLoc) (status := outcomeModel.status) (statusText := outcomeModel.statusText)
    unfold objId at hDataToPerm
    simp only [Perm.dfrac_exclusive] at hDataToPerm
    imod hDataToPerm $$ HidData HstCell HstTextCell with HdataOwn
    have hCodeValid : «core-internal».errors.sdkErrors.SdkErrorCode.valid [0x43, 0x4C, 0x49, 0x45, 0x4E, 0x54, 0x5F, 0x48, 0x54, 0x54, 0x50, 0x5F, 0x41, 0x55, 0x54, 0x48, 0x45, 0x4E, 0x54, 0x49, 0x43, 0x41, 0x54, 0x49, 0x4F, 0x4E] := by
      unfold «core-internal».errors.sdkErrors.SdkErrorCode.valid; simp
    wp_apply (hSdkFun [0x43, 0x4C, 0x49, 0x45, 0x4E, 0x54, 0x5F, 0x48, 0x54, 0x54, 0x50, 0x5F, 0x41, 0x55, 0x54, 0x48, 0x45, 0x4E, 0x54, 0x49, 0x43, 0x41, 0x54, 0x49, 0x4F, 0x4E] _ dataLoc ⟨outcomeModel.status, outcomeModel.statusText⟩) $$ [HdataOwn] with %dataAfter %errRet ⟨_, -⟩
    · isplitr
      · ipureintro; exact hCodeValid
      isplitl [HdataOwn]
      · iexact HdataOwn
      · ipureintro; trivial
    wp_store; wp_pures
    imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
    imodintro; iapply Hpost; ileft
    iexists il_val(#(.loc verLoc)), (.error errRet)
    isplitr; · ipureintro; rfl
    isplitl [HidOut HstatusOut HbodyOut HstatusTextOut]
    · iexists outLoc
      isplitr
      · ipureintro; rfl
      iframe HidOut HstatusOut HbodyOut HstatusTextOut
    isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
    · iexists ctxLoc
      isplitr
      · ipureintro; rfl
      iframe HidCtx HreqVer Hfallback Henv Htrans
      isplitl [HcliField]
      · iexists cliLoc; iframe HcliField; iexact HcliArr
      · ipureintro; exact ⟨hEnvValid, hTransValid⟩
    iframe Hverdict
    ipureintro; intro _; exact ⟨errRet, rfl⟩
  · rw [show decide (outcomeModel.status = 401) = false by simp [hAuth401]]
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    by_cases hAuth403 : outcomeModel.status = 403
    · rw [show decide (outcomeModel.status = 403) = true by simp [hAuth403]]
      wp_pures; wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      rw [show decide (outcomeModel.status = 403) = true by simp [hAuth403]]
      wp_pures; wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩; · itrivial
      wp_pures; wp_store; wp_pures
      wp_apply wp_allocObj _ (by decide) $$ [] with %dataLoc HdataCells
      · itrivial
      simp only [fieldCells]
      icases HdataCells with ⟨HidData, HstCell, HstTextCell, HtextCell, -⟩
      wp_pures; wp_store; wp_store; wp_store; wp_pures
      have hDataToPerm := «core-internal».errors.sdkErrors.SdkHttpErrorData.toPermCells (GF := GF) (p := .exclusive) (l := dataLoc) (status := outcomeModel.status) (statusText := outcomeModel.statusText)
      unfold objId at hDataToPerm
      simp only [Perm.dfrac_exclusive] at hDataToPerm
      imod hDataToPerm $$ HidData HstCell HstTextCell with HdataOwn
      have hCodeValid : «core-internal».errors.sdkErrors.SdkErrorCode.valid [0x43, 0x4C, 0x49, 0x45, 0x4E, 0x54, 0x5F, 0x48, 0x54, 0x54, 0x50, 0x5F, 0x46, 0x4F, 0x52, 0x42, 0x49, 0x44, 0x44, 0x45, 0x4E] := by
        unfold «core-internal».errors.sdkErrors.SdkErrorCode.valid; simp
      wp_apply (hSdkFun [0x43, 0x4C, 0x49, 0x45, 0x4E, 0x54, 0x5F, 0x48, 0x54, 0x54, 0x50, 0x5F, 0x46, 0x4F, 0x52, 0x42, 0x49, 0x44, 0x44, 0x45, 0x4E] _ dataLoc ⟨outcomeModel.status, outcomeModel.statusText⟩) $$ [HdataOwn] with %dataAfter %errRet ⟨_, -⟩
      · isplitr
        · ipureintro; exact hCodeValid
        isplitl [HdataOwn]
        · iexact HdataOwn
        · ipureintro; trivial
      wp_store; wp_pures
      imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc verLoc)), (.error errRet)
      isplitr; · ipureintro; rfl
      isplitl [HidOut HstatusOut HbodyOut HstatusTextOut]
      · iexists outLoc
        isplitr
        · ipureintro; rfl
        iframe HidOut HstatusOut HbodyOut HstatusTextOut
      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
      · iexists ctxLoc
        isplitr
        · ipureintro; rfl
        iframe HidCtx HreqVer Hfallback Henv Htrans
        isplitl [HcliField]
        · iexists cliLoc; iframe HcliField; iexact HcliArr
        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
      iframe Hverdict
      ipureintro; intro _; exact ⟨errRet, rfl⟩
    · rw [show decide (outcomeModel.status = 403) = false by simp [hAuth403]]
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      by_cases h5xx : 500 ≤ outcomeModel.status
      · rw [show decide (outcomeModel.status < 500) = false by simp [decide_eq_false_iff_not]; omega]
        wp_pures; wp_pures
        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
        wp_pures; wp_load; wp_pures
        wp_apply (wp_intToString outcomeModel.status) $$ [] with -; · itrivial
        wp_pures
        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
        wp_pures; wp_load; wp_pures
        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
        wp_pures; wp_load; wp_pures
        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
        wp_pures; wp_load; wp_pures
        wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩; · itrivial
        wp_pures; wp_store; wp_pures
        wp_apply wp_allocObj _ (by decide) $$ [] with %dataLoc HdataCells
        · itrivial
        simp only [fieldCells]
        icases HdataCells with ⟨HidData, HstCell, HstTextCell, HtextCell, -⟩
        wp_pures; wp_store; wp_store; wp_store; wp_pures
        have hDataToPerm := «core-internal».errors.sdkErrors.SdkHttpErrorData.toPermCells (GF := GF) (p := .exclusive) (l := dataLoc) (status := outcomeModel.status) (statusText := outcomeModel.statusText)
        unfold objId at hDataToPerm
        simp only [Perm.dfrac_exclusive] at hDataToPerm
        imod hDataToPerm $$ HidData HstCell HstTextCell with HdataOwn
        have hCodeValid : «core-internal».errors.sdkErrors.SdkErrorCode.valid [0x45, 0x52, 0x41, 0x5F, 0x4E, 0x45, 0x47, 0x4F, 0x54, 0x49, 0x41, 0x54, 0x49, 0x4F, 0x4E, 0x5F, 0x46, 0x41, 0x49, 0x4C, 0x45, 0x44] := by
          unfold «core-internal».errors.sdkErrors.SdkErrorCode.valid; simp
        wp_apply (hSdkFun [0x45, 0x52, 0x41, 0x5F, 0x4E, 0x45, 0x47, 0x4F, 0x54, 0x49, 0x41, 0x54, 0x49, 0x4F, 0x4E, 0x5F, 0x46, 0x41, 0x49, 0x4C, 0x45, 0x44] _ dataLoc ⟨outcomeModel.status, outcomeModel.statusText⟩) $$ [HdataOwn] with %dataAfter %errRet ⟨_, -⟩
        · isplitr
          · ipureintro; exact hCodeValid
          isplitl [HdataOwn]
          · iexact HdataOwn
          · ipureintro; trivial
        wp_store; wp_pures
        imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc verLoc)), (.error errRet)
        isplitr; · ipureintro; rfl
        isplitl [HidOut HstatusOut HbodyOut HstatusTextOut]
        · iexists outLoc
          isplitr
          · ipureintro; rfl
          iframe HidOut HstatusOut HbodyOut HstatusTextOut
        isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
        · iexists ctxLoc
          isplitr
          · ipureintro; rfl
          iframe HidCtx HreqVer Hfallback Henv Htrans
          isplitl [HcliField]
          · iexists cliLoc; iframe HcliField; iexact HcliArr
          · ipureintro; exact ⟨hEnvValid, hTransValid⟩
        iframe Hverdict
        ipureintro; intro _; exact ⟨errRet, rfl⟩
      · rw [show decide (outcomeModel.status < 500) = true by simp; omega]
        wp_pures; wp_pures
        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
        wp_pures; wp_load; wp_pures
        wp_apply (parseJsonRpcErrorBody.wp_core discoverBoundary hContract permission outcomeModel.body) $$ [] with %parseOutcome HparseOutcome
        · ipureintro; trivial
        icases HparseOutcome with (⟨%rpcVal, %rpcOpt, %rfl, HrpcNullable, %hParseEnsures⟩ | ⟨%thrown, %rfl, %hParseThrows⟩)
        · cases rpcOpt with
          | none =>
            isimp only [nullable_none] at HrpcNullable
            icases HrpcNullable with %rfl
            wp_pures
            wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩; · itrivial
            wp_pures; wp_store; wp_pures
            imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
            imodintro; iapply Hpost; ileft
            iexists il_val(#(.loc verLoc)), .legacy
            isplitr; · ipureintro; rfl
            isplitl [HidOut HstatusOut HbodyOut HstatusTextOut]
            · iexists outLoc
              isplitr
              · ipureintro; rfl
              iframe HidOut HstatusOut HbodyOut HstatusTextOut
            isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
            · iexists ctxLoc
              isplitr
              · ipureintro; rfl
              iframe HidCtx HreqVer Hfallback Henv Htrans
              isplitl [HcliField]
              · iexists cliLoc; iframe HcliField; iexact HcliArr
              · ipureintro; exact ⟨hEnvValid, hTransValid⟩
            iframe Hverdict
            ipureintro; rintro (h401 | h403 | h500)
            · exact False.elim (hAuth401 h401)
            · exact False.elim (hAuth403 h403)
            · exact False.elim (h5xx h500)
          | some rpcModel =>
            isimp only [nullable_some] at HrpcNullable
            have hDataOk : Intent.UnknownNoForeign rpcModel.data ∧ rpcModel.data.isArray = false :=
              hParseEnsures rpcModel rfl
            iunfold classifyRpcError.outcome.own at HrpcNullable
            icases HrpcNullable with ⟨%rpcLoc, %rfl, HidRpc, HcodeRpc, HmsgRpc, %dataW, HdataField, HdataAt⟩
            wp_pures
            have hRpcMake :
                objId (GF := GF) permission rpcLoc -∗
                (rpcLoc .ₗ "code") ↦{permission.dfrac} some il_val(#(.int rpcModel.code)) -∗
                (rpcLoc .ₗ "message") ↦{permission.dfrac} some il_val(#(.str16 rpcModel.message)) -∗
                (rpcLoc .ₗ "data") ↦{permission.dfrac} some dataW -∗
                unknownAt (GF := GF) dataW rpcModel.data -∗
                classifyRpcError.outcome.own (GF := GF) permission il_val(#(.loc rpcLoc)) rpcModel := by
              iintro Hid Hcode Hmsg Hdf Hda
              unfold classifyRpcError.outcome.own objId
              iexists rpcLoc
              isplitr
              · ipureintro; rfl
              iframe Hid Hcode Hmsg
              iexists dataW; iframe Hdf Hda
            ihave HrpcRe := hRpcMake $$ HidRpc HcodeRpc HmsgRpc HdataField HdataAt
            have hCtxMake :
                (ctxLoc ↦{permission.dfrac} some il_val(#0)) -∗
                (ctxLoc .ₗ "clientModernVersions") ↦{permission.dfrac} some il_val(#(.loc cliLoc)) -∗
                arrayAt (GF := GF) cliLoc Perm.frozen.dfrac strElem contextModel.clientModernVersions -∗
                (ctxLoc .ₗ "requestedVersion") ↦{permission.dfrac} some il_val(#(.str16 contextModel.requestedVersion)) -∗
                (ctxLoc .ₗ "fallbackAvailable") ↦{permission.dfrac} some il_val(#contextModel.fallbackAvailable) -∗
                (ctxLoc .ₗ "environment") ↦{permission.dfrac} some il_val(#(.str16 contextModel.environment)) -∗
                (ctxLoc .ₗ "transportKind") ↦{permission.dfrac} some il_val(#(.str16 contextModel.transportKind)) -∗
                ProbeClassifierContext.own (GF := GF) permission il_val(#(.loc ctxLoc)) contextModel := by
              iintro Hid Hcli Harr Hreq Hfb HenvF HtransF
              unfold ProbeClassifierContext.own objId
              iexists ctxLoc
              isplitr
              · ipureintro; rfl
              iframe Hid Hreq Hfb HenvF HtransF
              isplitl [Hcli Harr]
              · iexists cliLoc; iframe Hcli Harr
              · ipureintro; exact ⟨hEnvValid, hTransValid⟩
            ihave HctxRe := hCtxMake $$ HidCtx HcliField HcliArr HreqVer Hfallback Henv Htrans
            wp_apply (classifyRpcError.wp_core discoverBoundary hContract permission il_val(#(.loc rpcLoc)) rpcModel il_val(#(.loc ctxLoc)) contextModel)
                $$ [HrpcRe HctxRe] with %rpcCallOutcome HrpcCallOutcome
            · isplitl [HrpcRe]
              · iexact HrpcRe
              isplitl [HctxRe]
              · iexact HctxRe
              · ipureintro; exact hDataOk
            icases HrpcCallOutcome with (⟨%verVal, %verModel, %rfl, -, HctxOut, HverOut, -⟩ | ⟨%thrown, %rfl, -, -, %hRpcThrows⟩)
            · wp_pures; imodintro; iapply Hpost; ileft
              iexists verVal, verModel
              isplitr; · ipureintro; rfl
              isplitl [HidOut HstatusOut HbodyOut HstatusTextOut]
              · iexists outLoc
                isplitr
                · ipureintro; rfl
                iframe HidOut HstatusOut HbodyOut HstatusTextOut
              iunfold ProbeClassifierContext.own at HctxOut
              iunfold objId at HctxOut
              iframe HctxOut HverOut
              ipureintro; rintro (h401 | h403 | h500)
              · exact False.elim (hAuth401 h401)
              · exact False.elim (hAuth403 h403)
              · exact False.elim (h5xx h500)
            · exact False.elim hRpcThrows
        · exact False.elim hParseThrows

theorem classifyHttpError.wp_proof
    (_h_SdkHttpError_new : «core-internal».errors.sdkErrors.SdkHttpError.new.spec (GF := GF))
    (_wp_parseJsonRpcErrorBody : parseJsonRpcErrorBody.spec (GF := GF))
    (_wp_classifyRpcError : classifyRpcError.spec (GF := GF)) :
    classifyHttpError.spec (GF := GF) :=
  classifyHttpError.wp_core

end

end McpProbeClassifier.src.client.probeClassifier
