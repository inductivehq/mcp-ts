import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyResult
import McpProbeClassifier.Triple.«core-internal».wire.codec.WireCodec.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».wire.codec.WireCodec.validateResult_1
import McpProbeClassifier.Triple.«core-internal».wire.codec.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».wire.codec.codecForVersion
import McpProbeClassifier.Spec.«core-internal».wire.codec.MODERN_WIRE_REVISION
import McpProbeClassifier.Proof.«core-internal».wire.codec.MODERN_WIRE_REVISION
import McpProbeClassifier.Triple.«core-internal».types.errors.UnsupportedProtocolVersionError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».types.errors.UnsupportedProtocolVersionError.new

namespace McpProbeClassifier.src.client.probeClassifier
open InductiveLean InductiveLean.TypeScript

theorem List.find?_eq_some_unique_firstShared {preferred : List (List UInt16)}
    {pred : List UInt16 → Bool} {matched candidate : List UInt16}
    (hFind : preferred.find? pred = some matched)
    (hFirst : Intent.FirstShared preferred (fun version => pred version = true) candidate) :
    matched = candidate := by
  obtain ⟨skipped, remaining, hEq, hCandPred, hNoneEarlier⟩ := hFirst
  subst hEq
  induction skipped with
  | nil =>
    simp only [List.nil_append, List.find?_cons, hCandPred, Option.some.injEq] at hFind
    exact hFind.symm
  | cons headSkipped tailSkipped ih =>
    have hHeadFalse : pred headSkipped = false := by
      cases hP : pred headSkipped with
      | false => rfl
      | true => exact False.elim (hNoneEarlier headSkipped List.mem_cons_self hP)
    simp only [List.cons_append, List.find?_cons, hHeadFalse] at hFind
    exact ih (fun earlier hMem => hNoneEarlier earlier (List.mem_cons_of_mem _ hMem)) hFind

theorem List.find?_eq_none_mem {items : List (List UInt16)}
    {pred : List UInt16 → Bool} {candidate : List UInt16}
    (hNone : items.find? pred = none) (hMem : candidate ∈ items) :
    pred candidate = false := by
  induction items with
  | nil => simp at hMem
  | cons head tail ih =>
    simp only [List.find?_cons] at hNone
    cases hP : pred head with
    | true => rw [hP] at hNone; simp at hNone
    | false =>
      rw [hP] at hNone
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hInTail
      · exact hP
      · exact ih hNone hInTail

theorem List.find?_eq_none_not_firstShared {preferred : List (List UInt16)}
    {pred : List UInt16 → Bool} {candidate : List UInt16}
    (hNone : preferred.find? pred = none)
    (hFirst : Intent.FirstShared preferred (fun version => pred version = true) candidate) :
    False := by
  obtain ⟨skipped, remaining, hEq, hCandPred, -⟩ := hFirst
  have hMem : candidate ∈ preferred := by rw [hEq]; simp
  have hNot := List.find?_eq_none_mem hNone hMem
  rw [hCandPred] at hNot
  cases hNot

section
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyResult.wp_core :
    classifyResult.spec (GF := GF) := by
  intro discoverBoundary hContract permission result resultModel context contextModel
  obtain ⟨hCodecForVersion, hValidateResult, _, _, _, _, _, _, _, _, _, hUnsupportedNew⟩ := hContract
  iintro %post ⟨#Hresult, Hcontext, -⟩ Hpost
  unfold ProbeClassifierContext.own objId
  icases Hcontext with ⟨%ctxLoc, %rfl, HidCtx, ⟨%cliLoc, HcliField, #HcliArr⟩, HreqVer, Hfallback, Henv, %hEnvValid, Htrans, %hTransValid⟩
  wp_rec
  wp_pures
  wp_apply («core-internal».wire.codec.MODERN_WIRE_REVISION.wp_proof) $$ [] with %wireRev ⟨%hWireRev, -⟩
  · ipureintro; trivial
  subst hWireRev
  wp_pures
  have hCodecCall := hCodecForVersion (some [0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38])
  simp only [optionVal] at hCodecCall
  wp_apply hCodecCall $$ [] with %codec ⟨%hIsCodec, %hCodecNeNull, %hCodecNeUndef⟩
  · ipureintro; rfl
  wp_pures
  wp_apply (wp_checkReference_value codec _ hCodecNeNull hCodecNeUndef) $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hValidateResult Unit voidElem Perm.frozen codec il_val(utf16("server/discover")) () result resultModel) $$ [Hresult] with %parsedVal %parsedModel ⟨_, _, #Hparsed, %hValEnsures⟩
  · isplitr
    · ipureintro; trivial
    isplitr
    · iexact Hresult
    · ipureintro; exact hIsCodec
  obtain ⟨hValTrue, hValNone⟩ := hValEnsures
  cases parsedModel with
  | «false_not-in-era» =>
    unfold «core-internal».wire.codec.ValidateOutcome.own objId
    icases Hparsed with ⟨%parsedLoc, %rfl, -, Hok, -⟩
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply (ProbeVerdict.legacy.wp_alloc) $$ [] with %verdictLoc ⟨HidVer, HkindVer⟩
    · itrivial
    wp_pures
    wp_store
    wp_pures
    imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
    imodintro
    iapply Hpost
    ileft
    iexists il_val(#(.loc verdictLoc)), .legacy
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hresult
    isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
    · iexists ctxLoc
      isplitr
      · ipureintro; rfl
      iframe HidCtx HreqVer Hfallback Henv Htrans
      isplitl [HcliField]
      · iexists cliLoc; iframe HcliField; iexact HcliArr
      · ipureintro; exact ⟨hEnvValid, hTransValid⟩
    iframe Hverdict
    ipureintro
    intro discover hDiscover
    have hEqTrue := hValTrue discover hDiscover
    cases hEqTrue
  | false_invalid reason =>
    unfold «core-internal».wire.codec.ValidateOutcome.own objId
    icases Hparsed with ⟨%parsedLoc, %rfl, -, Hok, -⟩
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply (ProbeVerdict.legacy.wp_alloc) $$ [] with %verdictLoc ⟨HidVer, HkindVer⟩
    · itrivial
    wp_pures
    wp_store
    wp_pures
    imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
    imodintro
    iapply Hpost
    ileft
    iexists il_val(#(.loc verdictLoc)), .legacy
    isplitr
    · ipureintro; rfl
    isplitr
    · iexact Hresult
    isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
    · iexists ctxLoc
      isplitr
      · ipureintro; rfl
      iframe HidCtx HreqVer Hfallback Henv Htrans
      isplitl [HcliField]
      · iexists cliLoc; iframe HcliField; iexact HcliArr
      · ipureintro; exact ⟨hEnvValid, hTransValid⟩
    iframe Hverdict
    ipureintro
    intro discover hDiscover
    have hEqTrue := hValTrue discover hDiscover
    cases hEqTrue
  | «true» discover =>
    unfold «core-internal».wire.codec.ValidateOutcome.own objId
    icases Hparsed with ⟨%parsedLoc, %rfl, -, Hok, ⟨%discVal, HdiscField, #Hdisc⟩⟩
    ihave #HdiscCopy := Hdisc
    iunfold «core-internal».types.types.DiscoverResult.own at Hdisc
    icases Hdisc with ⟨%discLoc, %rfl, -, ⟨%supLoc, HsupField, #HsupArr⟩, -, -, -⟩
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures
    let callback : Val := il_val%
      λ version,
        &exceptionDoThrows (
          let t₂₄ := #(.loc supLoc);
          let r₂₅ := &checkReference t₂₄ &(referenceTypeError (some "includes") "call");
          match r₂₅ with
          | injl(t₂₅) => let t₂₆ := version;
            return: injl(&arrayIncludes t₂₅ t₂₆)
          | injr(e) => return: injr(e))
    have hCallback : ∀ elemVal elemVer, elemVer ∈ contextModel.clientModernVersions →
        {{ arrayAt (GF := GF) supLoc Perm.frozen.dfrac strElem discover.supportedVersions ∗ strElem elemVal elemVer }}
          il(&callback &elemVal)
        {{ (outcome : Val), RET outcome;
           (⌜outcome = il_val(injl(#(.bool (decide (elemVer ∈ discover.supportedVersions)))))⌝) ∨
           (∃ thrown, ⌜outcome = il_val(injr(&thrown))⌝ ∗ False) }} := by
      intro elemVal elemVer _
      iintro %cbPost ⟨Hsup, %hVal⟩ HcbPost
      subst hVal
      wp_rec
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_apply (wp_arrayIncludes (κ := List UInt16) (location := supLoc) (fraction := Perm.frozen.dfrac)
          (elementOwn := strElem) (models := discover.supportedVersions) elemVer) $$ [Hsup] with -
      · iexact Hsup
      wp_pures
      imodintro
      iapply HcbPost
      ileft
      ipureintro
      simp
    wp_apply (wp_arrayFindE (P := strElem) (ms := contextModel.clientModernVersions)
        (g := fun ver => decide (ver ∈ discover.supportedVersions))
        (E := fun _ => iprop(False))
        (frame := arrayAt (GF := GF) supLoc Perm.frozen.dfrac strElem discover.supportedVersions)
        hCallback) $$ [HcliArr HsupArr] with %findOutcome ⟨_, Hfound⟩
    · isplitl [HsupArr]
      · iexact HsupArr
      · iexact HcliArr
    icases Hfound with (⟨%overlapVal, %rfl, Hoverlap⟩ | ⟨%thrown, %rfl, %hFalse⟩)
    · cases hFind : contextModel.clientModernVersions.find? (fun ver => decide (ver ∈ discover.supportedVersions)) with
      | some matchedVer =>
        isimp only [hFind, nullable_some] at Hoverlap
        icases Hoverlap with %rfl
        wp_pures
        wp_apply wp_checkReference_loc $$ [] with -
        · itrivial
        wp_pures
        wp_load
        wp_pures
        wp_apply ProbeVerdict.modern.wp_alloc $$ [] with %verdictLoc ⟨HidVer, HkindVer, HverVer, HdiscVer⟩
        · itrivial
        wp_pures
        wp_store
        wp_store
        wp_store
        wp_pures
        imod ProbeVerdict.modern.toPermCells permission $$ HidVer HkindVer HverVer HdiscVer HdiscCopy with Hverdict
        imodintro
        iapply Hpost
        ileft
        iexists il_val(#(.loc verdictLoc)), (.modern matchedVer discover)
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hresult
        isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
        · iexists ctxLoc
          isplitr
          · ipureintro; rfl
          iframe HidCtx HreqVer Hfallback Henv Htrans
          isplitl [HcliField]
          · iexists cliLoc; iframe HcliField; iexact HcliArr
          · ipureintro; exact ⟨hEnvValid, hTransValid⟩
        iframe Hverdict
        ipureintro
        intro discOut hDiscOut candVer hFirst
        have hEqTrue := hValTrue discOut hDiscOut
        cases hEqTrue
        have hEq := List.find?_eq_some_unique_firstShared hFind
          (by simpa [decide_eq_true_eq] using hFirst)
        subst hEq
        rfl
      | none =>
        isimp only [hFind, nullable_none] at Hoverlap
        icases Hoverlap with %rfl
        wp_pures
        wp_apply wp_checkReference_loc $$ [] with -
        · itrivial
        wp_pures
        wp_load
        wp_pures
        cases hFb : contextModel.fallbackAvailable with
        | true =>
          wp_pures
          wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verdictLoc ⟨HidVer, HkindVer⟩
          · itrivial
          wp_pures
          wp_store
          wp_pures
          imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
          imodintro
          iapply Hpost
          ileft
          iexists il_val(#(.loc verdictLoc)), .legacy
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hresult
          isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
          · iexists ctxLoc
            isplitr
            · ipureintro; rfl
            iframe HidCtx HreqVer Hfallback Henv Htrans
            isplitl [HcliField]
            · iexists cliLoc; iframe HcliField; iexact HcliArr
            · ipureintro; exact ⟨hEnvValid, hTransValid⟩
          iframe Hverdict
          ipureintro
          intro discOut hDiscOut candVer hFirst
          have hEqTrue := hValTrue discOut hDiscOut
          cases hEqTrue
          exact False.elim (List.find?_eq_none_not_firstShared hFind (by simpa [decide_eq_true_eq] using hFirst))
        | false =>
          wp_pures
          wp_apply (wp_arrayCopy (location := supLoc) (fraction := Perm.frozen.dfrac) (P := strElem) (ms := discover.supportedVersions)) $$ [HsupArr] with %copyLoc ⟨_, Hcopy⟩
          · iexact HsupArr
          wp_pures
          wp_apply wp_checkReference_loc $$ [] with -
          · itrivial
          wp_pures
          wp_load
          wp_pures
          wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verdictLoc ⟨HidVer, HkindVer, HerrVer⟩
          · itrivial
          wp_pures
          wp_store
          wp_pures
          wp_apply («core-internal».types.types.UnsupportedProtocolVersionErrorData.wp_alloc) $$ [] with %dataLoc ⟨HidData, HsupData, HreqData⟩
          · itrivial
          wp_pures
          wp_store
          wp_store
          wp_pures
          imod arrayAt_toPerm .frozen $$ Hcopy with HcopyFrozen
          imod «core-internal».types.types.UnsupportedProtocolVersionErrorData.toPermCells .exclusive $$ HidData HsupData HcopyFrozen HreqData with HdataOwn
          have hUnsupCall := hUnsupportedNew il_val(#(.loc dataLoc)) ⟨discover.supportedVersions, contextModel.requestedVersion⟩ none
          simp only [optionVal] at hUnsupCall
          wp_apply hUnsupCall $$ [HdataOwn] with %dataAfter %errRet ⟨_, -⟩
          · isplitl [HdataOwn]
            · iexact HdataOwn
            · ipureintro; trivial
          wp_store
          wp_pures
          imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
          imodintro
          iapply Hpost
          ileft
          iexists il_val(#(.loc verdictLoc)), (.error errRet)
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hresult
          isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
          · iexists ctxLoc
            isplitr
            · ipureintro; rfl
            iframe HidCtx HreqVer Hfallback Henv Htrans
            isplitl [HcliField]
            · iexists cliLoc; iframe HcliField; iexact HcliArr
            · ipureintro; exact ⟨hEnvValid, hTransValid⟩
          iframe Hverdict
          ipureintro
          intro discOut hDiscOut candVer hFirst
          have hEqTrue := hValTrue discOut hDiscOut
          cases hEqTrue
          exact False.elim (List.find?_eq_none_not_firstShared hFind (by simpa [decide_eq_true_eq] using hFirst))
    · exact False.elim hFalse

theorem classifyResult.wp_proof
    (_h_validateResult_1 : «core-internal».wire.codec.WireCodec.validateResult_1.spec (GF := GF))
    (_h_codecForVersion : «core-internal».wire.codec.codecForVersion.spec (GF := GF))
    (_wp_MODERN_WIRE_REVISION : «core-internal».wire.codec.MODERN_WIRE_REVISION.spec (GF := GF))
    (_h_new : «core-internal».types.errors.UnsupportedProtocolVersionError.new.spec (GF := GF)) :
    classifyResult.spec (GF := GF) :=
  classifyResult.wp_core

end

end McpProbeClassifier.src.client.probeClassifier
