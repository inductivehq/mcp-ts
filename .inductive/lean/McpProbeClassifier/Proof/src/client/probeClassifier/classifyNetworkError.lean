import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyNetworkError
import McpProbeClassifier.Spec.src.client.probeClassifier.isOpaqueFetchTypeError
import McpProbeClassifier.Proof.src.client.probeClassifier.isOpaqueFetchTypeError
import McpProbeClassifier.Triple.«core-internal».errors.sdkErrors.SdkError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».errors.sdkErrors.SdkError.new
import McpProbeClassifier.Spec.src.client.probeClassifier.describeError
import McpProbeClassifier.Proof.src.client.probeClassifier.describeError

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

private theorem classifyNetworkError_emitError
    (discoverBoundary : Intent.DiscoverBoundary) (hContract : Intent.DiscoverContract (GF := GF) discoverBoundary)
    (permission : Perm) (error : Val) (errorModel : Unknown)
    (hCells : errorModel.foreignCells) (ctxLoc cliLoc : Loc) (contextModel : ProbeClassifierContext.Model)
    (hEnvValid : ProbeEnvironment.valid contextModel.environment)
    (hTransValid : ProbeTransportKind.valid contextModel.transportKind)
    (post : Val → IProp GF) :
    ⊢ unknownAt (GF := GF) error errorModel -∗
      arrayAt (GF := GF) cliLoc Perm.frozen.dfrac strElem contextModel.clientModernVersions -∗
      (ctxLoc ↦{permission.dfrac} some il_val(#0)) -∗
      (ctxLoc .ₗ "clientModernVersions") ↦{permission.dfrac} some il_val(#(.loc cliLoc)) -∗
      (ctxLoc .ₗ "requestedVersion") ↦{permission.dfrac} some il_val(#(.str16 contextModel.requestedVersion)) -∗
      (ctxLoc .ₗ "fallbackAvailable") ↦{permission.dfrac} some il_val(#contextModel.fallbackAvailable) -∗
      (ctxLoc .ₗ "environment") ↦{permission.dfrac} some il_val(#(.str16 contextModel.environment)) -∗
      (ctxLoc .ₗ "transportKind") ↦{permission.dfrac} some il_val(#(.str16 contextModel.transportKind)) -∗
      (∀ res₁,
        ((∃ ret₁ retM₁,
            ⌜res₁ = il_val(injl(&ret₁))⌝ ∗
            unknownAt (GF := GF) error errorModel ∗
            ProbeClassifierContext.own (GF := GF) permission il_val(#(.loc ctxLoc)) contextModel ∗
            ProbeVerdict.own (GF := GF) permission ret₁ retM₁ ∗
            ⌜classifyNetworkError.ensures discoverBoundary { old := { error := errorModel, context := contextModel }, ret := retM₁ }⌝) ∨
         (∃ thrown,
            ⌜res₁ = il_val(injr(&thrown))⌝ ∗
            unknownAt (GF := GF) error errorModel ∗
            ProbeClassifierContext.own (GF := GF) permission il_val(#(.loc ctxLoc)) contextModel ∗
            ⌜classifyNetworkError.throws { old := { error := errorModel, context := contextModel }, thrown := thrown }⌝)) -∗
        post res₁) -∗
      WP il(v(&exceptionDoThrows)
        ((v(λ r₇,
           match r₇ with
           | injl(t₇) => injr(injl(injl(let o₂ := allocObj["kind", "error"];
             (o₂ .ₗ utf16("kind")) ← utf16("error");
             (o₂ .ₗ utf16("error")) ← (let t₈ := utf16("Version negotiation probe failed: ") ++ t₇;
              let t₉ := ref((#(), list((utf16("cause"), v(&error)))));
              let t₁₀ := (let o₃ := allocObj["cause"]; (o₃ .ₗ utf16("cause")) ← v(&error); o₃);
              v(&«core-internal».errors.sdkErrors.SdkError.new) utf16("ERA_NEGOTIATION_FAILED") t₈ t₉ t₁₀);
             o₂)))
           | injr(e) => injr(injl(injr(e)))))
         (v(&describeError) v(&error)))) {{ post }} := by
  have ⟨_, _, _, _, _, _, _, _, _, hSdkErrorNew, _, _⟩ := hContract
  have hSdkFun : ∀ (code msg : List UInt16) (dataVal : Val) (dataModel : Unknown) (opts : Val),
      {{ ⌜«core-internal».errors.sdkErrors.SdkErrorCode.valid code⌝ ∗
          unknownAt (GF := GF) dataVal dataModel ∗ True }}
        il(v(&«core-internal».errors.sdkErrors.SdkError.new) #(.str16 code) #(.str16 msg) &dataVal &opts)
      {{ (ret₁ : Val), RET ret₁; unknownAt (GF := GF) dataVal dataModel ∗ True }} := by
    intro code msg dVal dModel opts
    have h := hSdkErrorNew code msg dVal dModel (some opts)
    simpa only [optionVal] using h
  iintro #Herror #HcliArr HidC HcliF HreqF HfbF HenvF HtransF Hpost
  wp_apply (describeError.wp_core discoverBoundary hContract error errorModel) $$ [] with %descOutcome HdescOutcome
  · isplit
    · iexact Herror
    · ipureintro; exact hCells
  icases HdescOutcome with (⟨%msgStr, %rfl, -, %hDescEnsures⟩ | ⟨%thrown, %rfl, -, %hDescThrows⟩)
  · wp_pures
    wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩
    · itrivial
    wp_pures; wp_store; wp_pures
    wp_alloc dataRefLoc with HdataRefCell
    wp_pures
    wp_apply wp_allocObj _ (by decide) $$ [] with %optsLoc HoptsCells
    · itrivial
    simp only [fieldCells]
    icases HoptsCells with ⟨HidOpts, HcauseOptCell, -⟩
    wp_pures; wp_store; wp_pures
    have hMakeCause :
        unknownAt (GF := GF) error errorModel -∗
        unknownList (GF := GF) [error] [errorModel] := by
      iintro H
      unfold unknownList
      isplitl [H]
      · iexact H
      · unfold unknownList; itrivial
    ihave HcauseList := hMakeCause $$ Herror
    have hObjIntro := unknownAt_object_intro (GF := GF) (cell := dataRefLoc)
      (entries := [([0x63, 0x61, 0x75, 0x73, 0x65], errorModel)]) (values := [error]) (by simp)
    simp only [Unknown.entryVals, listVal, List.map] at hObjIntro
    imod hObjIntro $$ HdataRefCell HcauseList with #HdataUnknown
    have hCodeValid : «core-internal».errors.sdkErrors.SdkErrorCode.valid [0x45, 0x52, 0x41, 0x5F, 0x4E, 0x45, 0x47, 0x4F, 0x54, 0x49, 0x41, 0x54, 0x49, 0x4F, 0x4E, 0x5F, 0x46, 0x41, 0x49, 0x4C, 0x45, 0x44] := by
      unfold «core-internal».errors.sdkErrors.SdkErrorCode.valid; simp
    wp_apply (hSdkFun [0x45, 0x52, 0x41, 0x5F, 0x4E, 0x45, 0x47, 0x4F, 0x54, 0x49, 0x41, 0x54, 0x49, 0x4F, 0x4E, 0x5F, 0x46, 0x41, 0x49, 0x4C, 0x45, 0x44] _ il_val(#(.loc dataRefLoc)) (.object [([0x63, 0x61, 0x75, 0x73, 0x65], errorModel)]) il_val(#(.loc optsLoc))) $$ [] with %errRet ⟨-, -⟩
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
    isplitr
    · iexact Herror
    isplitl [HidC HcliF HreqF HfbF HenvF HtransF]
    · iunfold ProbeClassifierContext.own
      iunfold objId
      iexists ctxLoc
      isplitr
      · ipureintro; rfl
      iframe HidC HreqF HfbF HenvF HtransF
      isplitl [HcliF]
      · iexists cliLoc; iframe HcliF; iexact HcliArr
      · ipureintro; exact ⟨hEnvValid, hTransValid⟩
    iframe Hverdict
    ipureintro
    constructor
    · intro _; exact ⟨errRet, rfl⟩
    · intro _ _ _; exact ⟨errRet, rfl⟩
  · exact False.elim hDescThrows

theorem classifyNetworkError.wp_core :
    classifyNetworkError.spec (GF := GF) := by
  intro discoverBoundary hContract permission error errorModel context contextModel
  iintro %post ⟨#Herror, Hcontext, %hCells⟩ Hpost
  iunfold ProbeClassifierContext.own at Hcontext
  iunfold objId at Hcontext
  icases Hcontext with ⟨%ctxLoc, %rfl, HidCtx, ⟨%cliLoc, HcliField, #HcliArr⟩, HreqVer, Hfallback, Henv, %hEnvValid, Htrans, %hTransValid⟩
  wp_rec
  wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures; wp_load; wp_pures
  by_cases hBrowser : contextModel.environment = [0x62, 0x72, 0x6F, 0x77, 0x73, 0x65, 0x72]
  · rw [show decide (contextModel.environment = [0x62, 0x72, 0x6F, 0x77, 0x73, 0x65, 0x72]) = true by simp [hBrowser]]
    wp_pures; wp_pures
    wp_apply (isOpaqueFetchTypeError.wp_core discoverBoundary hContract error errorModel) $$ [] with %opaqueOutcome HopaqueOutcome
    · isplit
      · iexact Herror
      · ipureintro; exact hCells
    icases HopaqueOutcome with (⟨%isOpaque, %rfl, -, %hOpaqueEnsures⟩ | ⟨%thrown, %rfl, -, %hOpaqueThrows⟩)
    · cases isOpaque with
      | true =>
        wp_pures
        wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩
        · itrivial
        wp_pures; wp_store; wp_pures
        imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
        imodintro; iapply Hpost; ileft
        iexists il_val(#(.loc verLoc)), .legacy
        isplitr; · ipureintro; rfl
        isplitr
        · iexact Herror
        isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
        · iunfold ProbeClassifierContext.own
          iunfold objId
          iexists ctxLoc
          isplitr
          · ipureintro; rfl
          iframe HidCtx HreqVer Hfallback Henv Htrans
          isplitl [HcliField]
          · iexists cliLoc; iframe HcliField; iexact HcliArr
          · ipureintro; exact ⟨hEnvValid, hTransValid⟩
        iframe Hverdict
        ipureintro
        constructor
        · intro hNode
          rw [hBrowser] at hNode
          exact False.elim ((by decide : utf16 "browser" ≠ utf16 "node") hNode)
        · intro inner hForeign hPlain
          have hIsFalse := hOpaqueEnsures inner hForeign hPlain
          simp at hIsFalse
      | false =>
        wp_pures; wp_pures
        iapply (classifyNetworkError_emitError discoverBoundary hContract permission error errorModel hCells ctxLoc cliLoc contextModel hEnvValid hTransValid post) $$ Herror HcliArr HidCtx HcliField HreqVer Hfallback Henv Htrans Hpost
    · exact False.elim hOpaqueThrows
  · rw [show decide (contextModel.environment = [0x62, 0x72, 0x6F, 0x77, 0x73, 0x65, 0x72]) = false by simp [hBrowser]]
    wp_pures; wp_pures
    iapply (classifyNetworkError_emitError discoverBoundary hContract permission error errorModel hCells ctxLoc cliLoc contextModel hEnvValid hTransValid post) $$ Herror HcliArr HidCtx HcliField HreqVer Hfallback Henv Htrans Hpost

theorem classifyNetworkError.wp_proof
    (_wp_isOpaqueFetchTypeError : isOpaqueFetchTypeError.spec (GF := GF))
    (_h_new : «core-internal».errors.sdkErrors.SdkError.new.spec (GF := GF))
    (_wp_describeError : describeError.spec (GF := GF)) :
    classifyNetworkError.spec (GF := GF) :=
  classifyNetworkError.wp_core

end

end McpProbeClassifier.src.client.probeClassifier
