import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyProbeOutcome
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyResult
import McpProbeClassifier.Proof.src.client.probeClassifier.classifyResult
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyRpcError
import McpProbeClassifier.Proof.src.client.probeClassifier.classifyRpcError
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyHttpError
import McpProbeClassifier.Proof.src.client.probeClassifier.classifyHttpError
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyNetworkError
import McpProbeClassifier.Proof.src.client.probeClassifier.classifyNetworkError
import McpProbeClassifier.Triple.«core-internal».errors.sdkErrors.SdkError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».errors.sdkErrors.SdkError.new
import McpProbeClassifier.Spec.src.client.probeClassifier.describeError
import McpProbeClassifier.Proof.src.client.probeClassifier.describeError
import McpProbeClassifier.Triple.Error.Triples.Defs
import McpProbeClassifier.Spec.Error.new

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyProbeOutcome.wp_core :
    classifyProbeOutcome.spec (GF := GF) := by
  intro discoverBoundary hContract permission outcome outcomeModel context contextModel
  have ⟨_, _, _, hErrorNew, _, _, _, _, _, hSdkErrorNew, _, _⟩ := hContract
  have hSdkFunOpts : ∀ (code msg : List UInt16) (dataVal : Val) (dataModel : Unknown) (optsLoc : Loc),
      {{ ⌜«core-internal».errors.sdkErrors.SdkErrorCode.valid code⌝ ∗
          unknownAt (GF := GF) dataVal dataModel ∗ True }}
        il(v(&«core-internal».errors.sdkErrors.SdkError.new) #(.str16 code) #(.str16 msg) &dataVal #(.loc optsLoc))
      {{ (ret₁ : Val), RET ret₁; unknownAt (GF := GF) dataVal dataModel ∗ True }} := by
    intro code msg dVal dModel optsLoc
    have h := hSdkErrorNew code msg dVal dModel (some il_val(#(.loc optsLoc)))
    simpa only [optionVal] using h
  have hSdkFunNone : ∀ (code msg : List UInt16) (dataVal : Val) (dataModel : Unknown),
      {{ ⌜«core-internal».errors.sdkErrors.SdkErrorCode.valid code⌝ ∗
          unknownAt (GF := GF) dataVal dataModel ∗ True }}
        il(v(&«core-internal».errors.sdkErrors.SdkError.new) #(.str16 code) #(.str16 msg) &dataVal undefined)
      {{ (ret₁ : Val), RET ret₁; unknownAt (GF := GF) dataVal dataModel ∗ True }} := by
    intro code msg dVal dModel
    have h := hSdkErrorNew code msg dVal dModel none
    simpa only [optionVal] using h
  iintro %post ⟨Houtcome, Hcontext, %hPre⟩ Hpost
  wp_rec
  wp_pures
  cases outcomeModel with
  | result rawResult =>
    iunfold ProbeOutcome.own at Houtcome
    iunfold objId at Houtcome
    icases Houtcome with ⟨%outLoc, %rfl, HidOut, HkindOut, %resW, HresField, #HresAt⟩
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply (classifyResult.wp_core discoverBoundary hContract permission resW rawResult context contextModel) $$ [Hcontext] with %resOut HresOut
    · isplitl []
      · iexact HresAt
      isplitl [Hcontext]
      · iexact Hcontext
      · ipureintro; trivial
    icases HresOut with (⟨%verVal, %verModel, %rfl, -, HctxOut, HverOut, %hResEns⟩ | ⟨%thrown, %rfl, -, -, %hResThrows⟩)
    · wp_pures; imodintro; iapply Hpost; ileft
      iexists verVal, verModel
      isplitr; · ipureintro; rfl
      isplitl [HidOut HkindOut HresField]
      · iunfold ProbeOutcome.own
        iunfold objId
        iexists outLoc
        isplitr; · ipureintro; rfl
        iframe HidOut HkindOut
        iexists resW; iframe HresField; iexact HresAt
      iframe HctxOut HverOut
      ipureintro; exact hResEns
    · exact False.elim hResThrows
  | «rpc-error» code message data =>
    iunfold ProbeOutcome.own at Houtcome
    iunfold objId at Houtcome
    icases Houtcome with ⟨%outLoc, %rfl, HidOut, HkindOut, HcodeOut, HmsgOut, %dataW, HdataField, HdataAt⟩
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    have hRpcOutcomeMake :
        (outLoc ↦{permission.dfrac} some il_val(#0)) -∗
        (outLoc .ₗ "code") ↦{permission.dfrac} some il_val(#(.int code)) -∗
        (outLoc .ₗ "message") ↦{permission.dfrac} some il_val(#(.str16 message)) -∗
        (outLoc .ₗ "data") ↦{permission.dfrac} some dataW -∗
        unknownAt (GF := GF) dataW data -∗
        classifyRpcError.outcome.own (GF := GF) permission il_val(#(.loc outLoc)) ⟨code, message, data⟩ := by
      iintro Hid Hcode Hmsg Hdf Hda
      iunfold classifyRpcError.outcome.own
      iunfold objId
      iexists outLoc
      isplitr
      · ipureintro; rfl
      iframe Hid Hcode Hmsg
      iexists dataW; iframe Hdf Hda
    ihave HrpcOutcome := hRpcOutcomeMake $$ HidOut HcodeOut HmsgOut HdataField HdataAt
    wp_apply (classifyRpcError.wp_core discoverBoundary hContract permission il_val(#(.loc outLoc)) ⟨code, message, data⟩ context contextModel)
        $$ [HrpcOutcome Hcontext] with %rpcOut HrpcOut
    · isplitl [HrpcOutcome]
      · iexact HrpcOutcome
      isplitl [Hcontext]
      · iexact Hcontext
      · ipureintro; exact hPre
    icases HrpcOut with (⟨%verVal, %verModel, %rfl, HrpcAfter, HctxOut, HverOut, %hRpcEns⟩ | ⟨%thrown, %rfl, -, -, %hRpcThrows⟩)
    · iunfold classifyRpcError.outcome.own at HrpcAfter
      iunfold objId at HrpcAfter
      icases HrpcAfter with ⟨%outLoc', %hOutEq, HidOut', HcodeOut', HmsgOut', %dataW', HdataField', HdataAt'⟩
      have hLocEq : outLoc = outLoc' := by cases hOutEq; rfl
      subst hLocEq
      wp_pures; imodintro; iapply Hpost; ileft
      iexists verVal, verModel
      isplitr; · ipureintro; rfl
      isplitl [HidOut' HkindOut HcodeOut' HmsgOut' HdataField' HdataAt']
      · iunfold ProbeOutcome.own
        iunfold objId
        iexists outLoc
        isplitr
        · ipureintro; rfl
        iframe HidOut' HkindOut HcodeOut' HmsgOut'
        iexists dataW'; iframe HdataField' HdataAt'
      iframe HctxOut HverOut
      ipureintro; exact hRpcEns
    · exact False.elim hRpcThrows
  | «http-error» status body statusText =>
    iunfold ProbeOutcome.own at Houtcome
    iunfold objId at Houtcome
    icases Houtcome with ⟨%outLoc, %rfl, HidOut, HkindOut, HstatusOut, HbodyOut, HstatusTextOut⟩
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    have hHttpOutcomeMake :
        (outLoc ↦{permission.dfrac} some il_val(#0)) -∗
        (outLoc .ₗ "status") ↦{permission.dfrac} some il_val(#(.int status)) -∗
        (outLoc .ₗ "body") ↦{permission.dfrac} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) body) -∗
        (outLoc .ₗ "statusText") ↦{permission.dfrac} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) statusText) -∗
        classifyHttpError.outcome.own (GF := GF) permission il_val(#(.loc outLoc)) ⟨status, body, statusText⟩ := by
      iintro Hid Hst Hbody HstText
      iunfold classifyHttpError.outcome.own
      iunfold objId
      iexists outLoc
      isplitr
      · ipureintro; rfl
      iframe Hid Hst Hbody HstText
    ihave HhttpOutcome := hHttpOutcomeMake $$ HidOut HstatusOut HbodyOut HstatusTextOut
    wp_apply (classifyHttpError.wp_core discoverBoundary hContract permission il_val(#(.loc outLoc)) ⟨status, body, statusText⟩ context contextModel)
        $$ [HhttpOutcome Hcontext] with %httpOut HhttpOut
    · isplitl [HhttpOutcome]
      · iexact HhttpOutcome
      isplitl [Hcontext]
      · iexact Hcontext
      · ipureintro; trivial
    icases HhttpOut with (⟨%verVal, %verModel, %rfl, HhttpAfter, HctxOut, HverOut, %hHttpEns⟩ | ⟨%thrown, %rfl, -, -, %hHttpThrows⟩)
    · iunfold classifyHttpError.outcome.own at HhttpAfter
      iunfold objId at HhttpAfter
      icases HhttpAfter with ⟨%outLoc', %hOutEq, HidOut', HstOut', HbodyOut', HstTextOut'⟩
      have hLocEq : outLoc = outLoc' := by cases hOutEq; rfl
      subst hLocEq
      wp_pures; imodintro; iapply Hpost; ileft
      iexists verVal, verModel
      isplitr; · ipureintro; rfl
      isplitl [HidOut' HkindOut HstOut' HbodyOut' HstTextOut']
      · iunfold ProbeOutcome.own
        iunfold objId
        iexists outLoc
        isplitr
        · ipureintro; rfl
        iframe HidOut' HkindOut HstOut' HbodyOut' HstTextOut'
      iframe HctxOut HverOut
      ipureintro; exact hHttpEns
    · exact False.elim hHttpThrows
  | «network-error» error =>
    iunfold ProbeOutcome.own at Houtcome
    iunfold objId at Houtcome
    icases Houtcome with ⟨%outLoc, %rfl, HidOut, HkindOut, %errW, HerrField, #HerrAt⟩
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply (classifyNetworkError.wp_core discoverBoundary hContract permission errW error context contextModel)
        $$ [Hcontext] with %netOut HnetOut
    · isplitl []
      · iexact HerrAt
      isplitl [Hcontext]
      · iexact Hcontext
      · ipureintro; exact hPre
    icases HnetOut with (⟨%verVal, %verModel, %rfl, -, HctxOut, HverOut, %hNetEns⟩ | ⟨%thrown, %rfl, -, -, %hNetThrows⟩)
    · wp_pures; imodintro; iapply Hpost; ileft
      iexists verVal, verModel
      isplitr; · ipureintro; rfl
      isplitl [HidOut HkindOut HerrField]
      · iunfold ProbeOutcome.own
        iunfold objId
        iexists outLoc
        isplitr
        · ipureintro; rfl
        iframe HidOut HkindOut
        iexists errW; iframe HerrField; iexact HerrAt
      iframe HctxOut HverOut
      ipureintro; exact hNetEns.1
    · exact False.elim hNetThrows
  | «unusable-reply» error =>
    iunfold ProbeOutcome.own at Houtcome
    iunfold objId at Houtcome
    icases Houtcome with ⟨%outLoc, %rfl, HidOut, HkindOut, %errW, HerrField, #HerrAt⟩
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply (describeError.wp_core discoverBoundary hContract errW error) $$ [] with %descOut HdescOut
    · isplit
      · iexact HerrAt
      · ipureintro; exact hPre
    icases HdescOut with (⟨%msgStr, %rfl, -, %hDescEns⟩ | ⟨%thrown, %rfl, -, %hDescThrows⟩)
    · wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      wp_alloc dataRefLoc with HdataRefCell
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩
      · itrivial
      wp_pures; wp_store; wp_pures
      wp_apply wp_allocObj _ (by decide) $$ [] with %optsLoc HoptsCells
      · itrivial
      simp only [fieldCells]
      icases HoptsCells with ⟨HidOpts, HcauseOptCell, -⟩
      wp_pures; wp_store; wp_pures
      have hMakeCause :
          unknownAt (GF := GF) errW error -∗
          unknownList (GF := GF) [errW] [error] := by
        iintro H
        unfold unknownList
        isplitl [H]
        · iexact H
        · unfold unknownList; itrivial
      ihave HcauseList := hMakeCause $$ HerrAt
      have hObjIntro := unknownAt_object_intro (GF := GF) (cell := dataRefLoc)
        (entries := [([0x63, 0x61, 0x75, 0x73, 0x65], error)]) (values := [errW]) (by simp)
      simp only [Unknown.entryVals, listVal, List.map] at hObjIntro
      imod hObjIntro $$ HdataRefCell HcauseList with #HdataUnknown
      have hCodeValid : «core-internal».errors.sdkErrors.SdkErrorCode.valid [0x45, 0x52, 0x41, 0x5F, 0x4E, 0x45, 0x47, 0x4F, 0x54, 0x49, 0x41, 0x54, 0x49, 0x4F, 0x4E, 0x5F, 0x46, 0x41, 0x49, 0x4C, 0x45, 0x44] := by
        unfold «core-internal».errors.sdkErrors.SdkErrorCode.valid; simp
      wp_apply (hSdkFunOpts [0x45, 0x52, 0x41, 0x5F, 0x4E, 0x45, 0x47, 0x4F, 0x54, 0x49, 0x41, 0x54, 0x49, 0x4F, 0x4E, 0x5F, 0x46, 0x41, 0x49, 0x4C, 0x45, 0x44] _ il_val(#(.loc dataRefLoc)) (.object [([0x63, 0x61, 0x75, 0x73, 0x65], error)]) optsLoc) $$ [] with %errRet ⟨-, -⟩
      · isplitr
        · ipureintro; exact hCodeValid
        isplitl []
        · iexact HdataUnknown
        · ipureintro; trivial
      wp_store; wp_pures
      imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc verLoc)), (.error errRet)
      isplitr; · ipureintro; rfl
      isplitl [HidOut HkindOut HerrField]
      · iunfold ProbeOutcome.own
        iunfold objId
        iexists outLoc
        isplitr
        · ipureintro; rfl
        iframe HidOut HkindOut
        iexists errW; iframe HerrField; iexact HerrAt
      iframe Hcontext Hverdict
      ipureintro; exact ⟨errRet, rfl⟩
    · exact False.elim hDescThrows
  | «auth-required» error =>
    iunfold ProbeOutcome.own at Houtcome
    iunfold objId at Houtcome
    icases Houtcome with ⟨%outLoc, %rfl, HidOut, HkindOut, HerrField⟩
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩
    · itrivial
    wp_pures; wp_store; wp_store; wp_pures
    imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
    imodintro; iapply Hpost; ileft
    iexists il_val(#(.loc verLoc)), (.error error)
    isplitr; · ipureintro; rfl
    isplitl [HidOut HkindOut HerrField]
    · iunfold ProbeOutcome.own
      iunfold objId
      iexists outLoc
      isplitr
      · ipureintro; rfl
      iframe HidOut HkindOut HerrField
    iframe Hcontext Hverdict
    ipureintro; exact ⟨error, rfl⟩
  | closed =>
    iunfold ProbeOutcome.own at Houtcome
    iunfold objId at Houtcome
    icases Houtcome with ⟨%outLoc, %rfl, HidOut, HkindOut⟩
    iunfold ProbeClassifierContext.own at Hcontext
    iunfold objId at Hcontext
    icases Hcontext with ⟨%ctxLoc, %rfl, HidCtx, ⟨%cliLoc, HcliField, #HcliArr⟩, HreqVer, Hfallback, Henv, %hEnvValid, Htrans, %hTransValid⟩
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    by_cases hStdio : contextModel.transportKind = [0x73, 0x74, 0x64, 0x69, 0x6F]
    · rw [show decide (contextModel.transportKind = [0x73, 0x74, 0x64, 0x69, 0x6F]) = true by simp [hStdio]]
      wp_pures; wp_pures
      wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩
      · itrivial
      wp_pures; wp_store; wp_pures
      imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc verLoc)), .legacy
      isplitr; · ipureintro; rfl
      isplitl [HidOut HkindOut]
      · iunfold ProbeOutcome.own; iunfold objId
        iexists outLoc
        isplitr
        · ipureintro; rfl
        iframe HidOut HkindOut
      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
      · iunfold ProbeClassifierContext.own; iunfold objId
        iexists ctxLoc
        isplitr
        · ipureintro; rfl
        iframe HidCtx HreqVer Hfallback Henv Htrans
        isplitl [HcliField]
        · iexists cliLoc; iframe HcliField; iexact HcliArr
        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
      iframe Hverdict
      ipureintro; intro hHttp
      rw [hStdio] at hHttp
      exact False.elim ((by decide : utf16 "stdio" ≠ utf16 "http") hHttp)
    · rw [show decide (contextModel.transportKind = [0x73, 0x74, 0x64, 0x69, 0x6F]) = false by simp [hStdio]]
      wp_pures; wp_pures
      have hErrNewFun : ∀ (msg : List UInt16),
          {{ ⌜True⌝ }}
            il(v(&Error.new) #(.str16 msg) undefined)
          {{ (ret₁ : Val), RET ret₁;
             ⌜(∃ cell, ret₁ = il_val(#(.loc cell))) ∧ discoverBoundary.isPlainError ret₁⌝ }} := by
        intro msg
        have h := hErrorNew (some msg) none
        simpa only [optionVal] using h
      wp_apply (hErrNewFun _) $$ [] with %errObj %hErrObj
      · ipureintro; trivial
      rcases hErrObj with ⟨⟨errCell, rfl⟩, hPlainErr⟩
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
        iunfold ProbeClassifierContext.own; iunfold objId
        iexists ctxLoc
        isplitr
        · ipureintro; rfl
        iframe Hid Hreq Hfb HenvF HtransF
        isplitl [Hcli Harr]
        · iexists cliLoc; iframe Hcli Harr
        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
      ihave HctxRe := hCtxMake $$ HidCtx HcliField HcliArr HreqVer Hfallback Henv Htrans
      have hForeignCells : (Unknown.foreign il_val(#(.loc errCell))).foreignCells := by
        unfold Unknown.foreignCells Unknown.foreignIsCell
        exact Or.inl ⟨errCell, rfl⟩
      have hForeignAt : ⊢ unknownAt (GF := GF) il_val(#(.loc errCell)) (.foreign il_val(#(.loc errCell))) := by
        iunfold unknownAt; ipureintro; rfl
      wp_apply (classifyNetworkError.wp_core discoverBoundary hContract permission il_val(#(.loc errCell)) (.foreign il_val(#(.loc errCell))) il_val(#(.loc ctxLoc)) contextModel)
          $$ [HctxRe] with %netOut HnetOut
      · isplitl []
        · iapply hForeignAt
        isplitl [HctxRe]
        · iexact HctxRe
        · ipureintro; exact hForeignCells
      icases HnetOut with (⟨%verVal, %verModel, %rfl, -, HctxOut, HverOut, %hNetEns⟩ | ⟨%thrown, %rfl, -, -, %hNetThrows⟩)
      · wp_pures; imodintro; iapply Hpost; ileft
        iexists verVal, verModel
        isplitr; · ipureintro; rfl
        isplitl [HidOut HkindOut]
        · iunfold ProbeOutcome.own; iunfold objId
          iexists outLoc
          isplitr
          · ipureintro; rfl
          iframe HidOut HkindOut
        iframe HctxOut HverOut
        ipureintro; intro _
        exact hNetEns.2 il_val(#(.loc errCell)) rfl hPlainErr
      · exact False.elim hNetThrows
  | timeout timeoutMs =>
    iunfold ProbeOutcome.own at Houtcome
    iunfold objId at Houtcome
    icases Houtcome with ⟨%outLoc, %rfl, HidOut, HkindOut, HtoOut⟩
    iunfold ProbeClassifierContext.own at Hcontext
    iunfold objId at Hcontext
    icases Hcontext with ⟨%ctxLoc, %rfl, HidCtx, ⟨%cliLoc, HcliField, #HcliArr⟩, HreqVer, Hfallback, Henv, %hEnvValid, Htrans, %hTransValid⟩
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    by_cases hStdio : contextModel.transportKind = [0x73, 0x74, 0x64, 0x69, 0x6F]
    · rw [show decide (contextModel.transportKind = [0x73, 0x74, 0x64, 0x69, 0x6F]) = true by simp [hStdio]]
      wp_pures; wp_pures
      wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩
      · itrivial
      wp_pures; wp_store; wp_pures
      imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc verLoc)), .legacy
      isplitr; · ipureintro; rfl
      isplitl [HidOut HkindOut HtoOut]
      · iunfold ProbeOutcome.own; iunfold objId
        iexists outLoc
        isplitr
        · ipureintro; rfl
        iframe HidOut HkindOut HtoOut
      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
      · iunfold ProbeClassifierContext.own; iunfold objId
        iexists ctxLoc
        isplitr
        · ipureintro; rfl
        iframe HidCtx HreqVer Hfallback Henv Htrans
        isplitl [HcliField]
        · iexists cliLoc; iframe HcliField; iexact HcliArr
        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
      iframe Hverdict
      ipureintro; intro hHttp
      rw [hStdio] at hHttp
      exact False.elim ((by decide : utf16 "stdio" ≠ utf16 "http") hHttp)
    · rw [show decide (contextModel.transportKind = [0x73, 0x74, 0x64, 0x69, 0x6F]) = false by simp [hStdio]]
      wp_pures; wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      wp_apply (wp_intToString timeoutMs) $$ [] with -; · itrivial
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩
      · itrivial
      wp_pures; wp_store; wp_pures
      wp_alloc dataRefLoc with HdataRefCell
      wp_pures
      have hMakeTimeout : ⊢ unknownList (GF := GF) [il_val(#(.int timeoutMs))] [.number timeoutMs] := by
        unfold unknownList
        isplitl []
        · iunfold unknownAt; ipureintro; rfl
        · unfold unknownList; itrivial
      ihave HtimeoutList := hMakeTimeout
      have hObjIntro := unknownAt_object_intro (GF := GF) (cell := dataRefLoc)
        (entries := [([0x74, 0x69, 0x6D, 0x65, 0x6F, 0x75, 0x74], .number timeoutMs)])
        (values := [il_val(#(.int timeoutMs))]) (by simp)
      simp only [Unknown.entryVals, listVal, List.map] at hObjIntro
      imod hObjIntro $$ HdataRefCell HtimeoutList with #HdataUnknown
      have hCodeValid : «core-internal».errors.sdkErrors.SdkErrorCode.valid [0x52, 0x45, 0x51, 0x55, 0x45, 0x53, 0x54, 0x5F, 0x54, 0x49, 0x4D, 0x45, 0x4F, 0x55, 0x54] := by
        unfold «core-internal».errors.sdkErrors.SdkErrorCode.valid; simp
      wp_apply (hSdkFunNone [0x52, 0x45, 0x51, 0x55, 0x45, 0x53, 0x54, 0x5F, 0x54, 0x49, 0x4D, 0x45, 0x4F, 0x55, 0x54] _ il_val(#(.loc dataRefLoc)) (.object [([0x74, 0x69, 0x6D, 0x65, 0x6F, 0x75, 0x74], .number timeoutMs)])) $$ [] with %errRet ⟨-, -⟩
      · isplitr
        · ipureintro; exact hCodeValid
        isplitl []
        · iexact HdataUnknown
        · ipureintro; trivial
      wp_store; wp_pures
      imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc verLoc)), (.error errRet)
      isplitr; · ipureintro; rfl
      isplitl [HidOut HkindOut HtoOut]
      · iunfold ProbeOutcome.own; iunfold objId
        iexists outLoc
        isplitr
        · ipureintro; rfl
        iframe HidOut HkindOut HtoOut
      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
      · iunfold ProbeClassifierContext.own; iunfold objId
        iexists ctxLoc
        isplitr
        · ipureintro; rfl
        iframe HidCtx HreqVer Hfallback Henv Htrans
        isplitl [HcliField]
        · iexists cliLoc; iframe HcliField; iexact HcliArr
        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
      iframe Hverdict
      ipureintro; intro _; exact ⟨errRet, rfl⟩

theorem classifyProbeOutcome.wp_proof
    (_wp_classifyResult : classifyResult.spec (GF := GF))
    (_wp_classifyRpcError : classifyRpcError.spec (GF := GF))
    (_wp_classifyHttpError : classifyHttpError.spec (GF := GF))
    (_wp_classifyNetworkError : classifyNetworkError.spec (GF := GF))
    (_h_SdkError_new : «core-internal».errors.sdkErrors.SdkError.new.spec (GF := GF))
    (_wp_describeError : describeError.spec (GF := GF))
    (_h_Error_new : Error.new.spec (GF := GF)) :
    classifyProbeOutcome.spec (GF := GF) :=
  classifyProbeOutcome.wp_core

end

end McpProbeClassifier.src.client.probeClassifier
