import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyRpcError
import McpProbeClassifier.Spec.src.client.probeClassifier.UNSUPPORTED_PROTOCOL_VERSION
import McpProbeClassifier.Proof.src.client.probeClassifier.UNSUPPORTED_PROTOCOL_VERSION
import McpProbeClassifier.Spec.src.client.probeClassifier.parseSupportedList
import McpProbeClassifier.Proof.src.client.probeClassifier.parseSupportedList
import McpProbeClassifier.Spec.src.client.probeClassifier.parseRequested
import McpProbeClassifier.Proof.src.client.probeClassifier.parseRequested
import McpProbeClassifier.Triple.«core-internal».types.errors.UnsupportedProtocolVersionError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».types.errors.UnsupportedProtocolVersionError.new
import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.modernProtocolVersions
import McpProbeClassifier.Proof.«core-internal».shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION
import McpProbeClassifier.Proof.«core-internal».shared.protocolEras.isModernProtocolVersion
import McpProbeClassifier.Proof.«core-internal».shared.protocolEras.modernProtocolVersions
import McpProbeClassifier.Spec.src.client.probeClassifier.NOT_PROBE_RECOGNIZED
import McpProbeClassifier.Proof.src.client.probeClassifier.NOT_PROBE_RECOGNIZED
import McpProbeClassifier.Proof.src.client.probeClassifier.classifyResult

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem List.find?_some_mem {xs : List (List UInt16)} {p : List UInt16 → Bool} {x : List UInt16}
    (hFind : xs.find? p = some x) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp at hFind
  | cons h t ih =>
    simp only [List.find?_cons] at hFind
    cases hp : p h with
    | true =>
      rw [hp] at hFind
      simp only [Option.some.injEq] at hFind
      subst hFind
      exact ⟨List.mem_cons_self, hp⟩
    | false =>
      rw [hp] at hFind
      obtain ⟨hm, hpt⟩ := ih hFind
      exact ⟨List.mem_cons_of_mem _ hm, hpt⟩

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyRpcError.wp_core :
    classifyRpcError.spec (GF := GF) := by
  intro discoverBoundary hContract permission outcome outcomeModel context contextModel
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hUnsupportedNew⟩ := hContract
  iintro %post ⟨Houtcome, Hcontext, ⟨%hDataNF, %hDataNotArr⟩⟩ Hpost
  unfold classifyRpcError.outcome.own ProbeClassifierContext.own objId
  icases Houtcome with ⟨%outLoc, %rfl, HidOut, HcodeOut, HmsgOut, ⟨%dataVal, HdataOut, #Hdata⟩⟩
  icases Hcontext with ⟨%ctxLoc, %rfl, HidCtx, ⟨%cliLoc, HcliField, #HcliArr⟩, HreqVer, Hfallback, Henv, %hEnvValid, Htrans, %hTransValid⟩
  wp_rec
  wp_pures
  wp_apply wp_checkReference_loc $$ [] with -
  · itrivial
  wp_pures
  wp_load
  wp_load
  wp_load
  wp_pures
  wp_apply UNSUPPORTED_PROTOCOL_VERSION.wp_proof $$ [] with %unsupCode ⟨%hUnsupCode, -⟩
  · ipureintro; trivial
  subst hUnsupCode
  wp_pures
  by_cases hIsUnsupCode : outcomeModel.code = -32022
  · rw [hIsUnsupCode]
    simp only [decide_true]
    wp_pures
    wp_apply (parseSupportedList.wp_proof .frozen dataVal outcomeModel.data) $$ [Hdata] with %supOutcome HsupOutcome
    · isplit
      · iexact Hdata
      · ipureintro; exact ⟨hDataNF, hDataNotArr⟩
    icases HsupOutcome with (⟨%supVal, %supOpt, %rfl, -, HsupNullable, %hSupEnsures⟩ | ⟨%thrown, %rfl, -, %hSupThrows⟩)
    · cases supOpt with
      | none =>
        isimp only [nullable_none] at HsupNullable
        icases HsupNullable with %rfl
        wp_pures
        wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩
        · itrivial
        wp_pures
        wp_store
        wp_pures
        imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
        imodintro
        iapply Hpost
        ileft
        iexists il_val(#(.loc verLoc)), .legacy
        isplitr; · ipureintro; rfl
        isplitl [HidOut HcodeOut HmsgOut HdataOut]
        · iexists outLoc; isplitr; · ipureintro; rfl
          iframe HidOut HcodeOut HmsgOut
          iexists dataVal; iframe HdataOut; iexact Hdata
        isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
        · iexists ctxLoc; isplitr; · ipureintro; rfl
          iframe HidCtx HreqVer Hfallback Henv Htrans
          isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
          · ipureintro; exact ⟨hEnvValid, hTransValid⟩
        iframe Hverdict
        ipureintro
        intro _ supported hLists
        have hContr := (hSupEnsures supported).2 hLists
        cases hContr
      | some supported =>
        isimp only [nullable_some, arrayValueAt] at HsupNullable
        icases HsupNullable with ⟨%supLoc, %rfl, #HsupArr⟩
        wp_pures
        wp_apply (parseRequested.wp_proof dataVal outcomeModel.data) $$ [Hdata] with %reqOutcome HreqOutcome
        · isplit
          · iexact Hdata
          · ipureintro; exact ⟨hDataNF, hDataNotArr⟩
        icases HreqOutcome with (⟨%reqOpt, %rfl, -, -⟩ | ⟨%thrown, %rfl, -, %hReqThrows⟩)
        · -- Extract chosen requested version string cleanly without branching duplication
          have hReqBranch : ∀ (nextBody : Exp), True := fun _ => trivial
          cases reqOpt with
          | none =>
            wp_pures
            wp_apply wp_checkReference_loc $$ [] with -
            · itrivial
            wp_pures
            wp_load
            wp_pures
            wp_apply («core-internal».types.types.UnsupportedProtocolVersionErrorData.wp_alloc) $$ [] with %errDataLoc ⟨HidED, HsupED, HreqED⟩
            · itrivial
            wp_pures
            wp_store
            wp_store
            wp_pures
            imod «core-internal».types.types.UnsupportedProtocolVersionErrorData.toPermCells .exclusive $$ HidED HsupED HsupArr HreqED with HdataOwn
            have hUnsupCall := hUnsupportedNew il_val(#(.loc errDataLoc)) ⟨supported, contextModel.requestedVersion⟩ (some outcomeModel.message)
            simp only [optionVal] at hUnsupCall
            wp_apply hUnsupCall $$ [HdataOwn] with %dataAfter %errRet ⟨_, -⟩
            · isplitl [HdataOwn]
              · iexact HdataOwn
              · ipureintro; trivial
            wp_pures
            have wpModern : «core-internal».shared.protocolEras.modernProtocolVersions.spec (GF := GF) :=
              «core-internal».shared.protocolEras.modernProtocolVersions.wp_proof (GF := GF)
                («core-internal».shared.protocolEras.isModernProtocolVersion.wp_proof (GF := GF)
                  («core-internal».shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION.wp_proof (GF := GF)))
            wp_apply (wpModern .frozen supLoc supported) $$ [HsupArr] with %modOutcome HmodOutcome
            · isplit
              · iexact HsupArr
              · ipureintro; trivial
            icases HmodOutcome with (⟨%modLoc, %supportedModern, %rfl, -, #HmodArr, %hModEnsures⟩ | ⟨%thrown, %rfl, -, %hModThrows⟩)
            · have hModFilter : supportedModern = supported.filter (fun candidate => decide (¬ candidate < utf16 "2026-07-28")) :=
                hModEnsures
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              wp_load
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              let callback : Val := il_val%
                λ version,
                  &exceptionDoThrows (
                    let t₁₈ := #(.loc modLoc);
                    let r₁₉ := &checkReference t₁₈ &(referenceTypeError (some "includes") "call");
                    match r₁₉ with
                    | injl(t₁₉) => let t₂₀ := version;
                      return: injl(&arrayIncludes t₁₉ t₂₀)
                    | injr(e) => return: injr(e))
              have hCallback : ∀ elemVal elemVer, elemVer ∈ contextModel.clientModernVersions →
                  {{ arrayAt (GF := GF) modLoc Perm.frozen.dfrac strElem supportedModern ∗ strElem elemVal elemVer }}
                    il(&callback &elemVal)
                  {{ (outcome : Val), RET outcome;
                     (⌜outcome = il_val(injl(#(.bool (decide (elemVer ∈ supportedModern)))))⌝) ∨
                     (∃ thrown, ⌜outcome = il_val(injr(&thrown))⌝ ∗ False) }} := by
                intro elemVal elemVer _
                iintro %cbPost ⟨Hmod, %hVal⟩ HcbPost
                subst hVal
                wp_rec
                wp_pures
                wp_apply wp_checkReference_loc $$ [] with -
                · itrivial
                wp_pures
                wp_apply (wp_arrayIncludes (κ := List UInt16) (location := modLoc) (fraction := Perm.frozen.dfrac)
                    (elementOwn := strElem) (models := supportedModern) elemVer) $$ [Hmod] with -
                · iexact Hmod
                wp_pures
                imodintro
                iapply HcbPost
                ileft
                ipureintro
                simp
              wp_apply (wp_arrayFindE (P := strElem) (ms := contextModel.clientModernVersions)
                  (g := fun ver => decide (ver ∈ supportedModern))
                  (E := fun _ => iprop(False))
                  (frame := arrayAt (GF := GF) modLoc Perm.frozen.dfrac strElem supportedModern)
                  hCallback) $$ [HcliArr HmodArr] with %findOutcome ⟨_, Hfound⟩
              · isplitl [HmodArr]
                · iexact HmodArr
                · iexact HcliArr
              icases Hfound with (⟨%mutualVal, %rfl, Hmutual⟩ | ⟨%thrown, %rfl, %hFalse⟩)
              · cases hFind : contextModel.clientModernVersions.find? (fun ver => decide (ver ∈ supportedModern)) with
                | some matchedVer =>
                  isimp only [hFind, nullable_some] at Hmutual
                  icases Hmutual with %rfl
                  wp_pures
                  wp_apply ProbeVerdict.corrective.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HverVer, HerrVer⟩
                  · itrivial
                  wp_pures
                  wp_store
                  wp_store
                  wp_store
                  wp_pures
                  imod ProbeVerdict.corrective.toPermCells permission $$ HidVer HkindVer HverVer HerrVer with Hverdict
                  imodintro
                  iapply Hpost
                  ileft
                  iexists il_val(#(.loc verLoc)), (.corrective matchedVer errRet)
                  isplitr; · ipureintro; rfl
                  isplitl [HidOut HcodeOut HmsgOut HdataOut]
                  · iexists outLoc; isplitr; · ipureintro; rfl
                    iframe HidOut HcodeOut HmsgOut
                    iexists dataVal; iframe HdataOut; iexact Hdata
                  isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
                  · iexists ctxLoc; isplitr; · ipureintro; rfl
                    iframe HidCtx HreqVer Hfallback Henv Htrans
                    isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
                    · ipureintro; exact ⟨hEnvValid, hTransValid⟩
                  iframe Hverdict
                  ipureintro
                  intro _ supportedCand hLists
                  have hSupEq : some supported = some supportedCand := (hSupEnsures supportedCand).2 hLists
                  injection hSupEq with hEqSup
                  subst hEqSup
                  constructor
                  · intro candVer hFirst
                    have hCandPred : ∀ x, decide (x ∈ supportedModern) = true ↔ x ∈ supported ∧ Intent.IsModernProtocolVersion x := by
                      intro x
                      simp only [decide_eq_true_eq, hModFilter, List.mem_filter, Intent.IsModernProtocolVersion]
                    have hEq := List.find?_eq_some_unique_firstShared hFind
                      (by
                        obtain ⟨sk, rem, hSplit, hSh, hEar⟩ := hFirst
                        exact ⟨sk, rem, hSplit, (hCandPred candVer).2 hSh, fun e he hT => hEar e he ((hCandPred e).1 hT)⟩)
                    subst hEq
                    exact ⟨errRet, rfl⟩
                  · intro _ hNoShared
                    obtain ⟨hFindMem, hPredTrue⟩ := List.find?_some_mem hFind
                    simp only [decide_eq_true_eq, hModFilter, List.mem_filter, decide_eq_true_eq] at hPredTrue
                    exact False.elim (hNoShared matchedVer hFindMem hPredTrue.1 hPredTrue.2)
                | none =>
                  isimp only [hFind, nullable_none] at Hmutual
                  icases Hmutual with %rfl
                  wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -
                  · itrivial
                  wp_pures
                  wp_apply (wp_arrayLength (location := modLoc) (fraction := Perm.frozen.dfrac)
                      (elementOwn := strElem) (models := supportedModern)) $$ [HmodArr] with -
                  · iexact HmodArr
                  wp_pures
                  cases hModList : supportedModern with
                  | cons headMod tailMod =>
                    rw [show decide (((headMod :: tailMod).length : Int) ≤ 0) = false by simp [decide_eq_false_iff_not]]
                    wp_pures
                    wp_pures
                    wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩
                    · itrivial
                    wp_pures
                    wp_store
                    wp_store
                    wp_pures
                    imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
                    imodintro
                    iapply Hpost
                    ileft
                    iexists il_val(#(.loc verLoc)), (.error errRet)
                    isplitr; · ipureintro; rfl
                    isplitl [HidOut HcodeOut HmsgOut HdataOut]
                    · iexists outLoc; isplitr; · ipureintro; rfl
                      iframe HidOut HcodeOut HmsgOut
                      iexists dataVal; iframe HdataOut; iexact Hdata
                    isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
                    · iexists ctxLoc; isplitr; · ipureintro; rfl
                      iframe HidCtx HreqVer Hfallback Henv Htrans
                      isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
                      · ipureintro; exact ⟨hEnvValid, hTransValid⟩
                    iframe Hverdict
                    ipureintro
                    intro _ supportedCand hLists
                    have hSupEq : some supported = some supportedCand := (hSupEnsures supportedCand).2 hLists
                    injection hSupEq with hEqSup
                    subst hEqSup
                    constructor
                    · intro candVer hFirst
                      have hCandPred : ∀ x, decide (x ∈ supportedModern) = true ↔ x ∈ supported ∧ Intent.IsModernProtocolVersion x := by
                        intro x
                        simp only [decide_eq_true_eq, hModFilter, List.mem_filter, Intent.IsModernProtocolVersion]
                      exact False.elim (List.find?_eq_none_not_firstShared hFind
                        (by
                          obtain ⟨sk, rem, hSplit, hSh, hEar⟩ := hFirst
                          exact ⟨sk, rem, hSplit, (hCandPred candVer).2 hSh, fun e he hT => hEar e he ((hCandPred e).1 hT)⟩))
                    · intro _ _; exact ⟨errRet, rfl⟩
                  | nil =>
                    simp only [List.length_nil]
                    rw [show decide (((0 : Nat) : Int) ≤ 0) = true by simp]
                    wp_pures
                    wp_pures
                    wp_apply wp_checkReference_loc $$ [] with -
                    · itrivial
                    wp_pures
                    wp_load
                    wp_pures
                    have hNoMod : ¬ (∃ modernVersion, modernVersion ∈ supported ∧ Intent.IsModernProtocolVersion modernVersion) := by
                      rintro ⟨mVer, hMem, hIsMod⟩
                      have hInFilter : mVer ∈ supported.filter (fun candidate => decide (¬ candidate < utf16 "2026-07-28")) :=
                        List.mem_filter.2 ⟨hMem, decide_eq_true hIsMod⟩
                      rw [← hModFilter, hModList] at hInFilter
                      cases hInFilter
                    cases hFb : contextModel.fallbackAvailable with
                    | true =>
                      wp_pures
                      wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩
                      · itrivial
                      wp_pures; wp_store; wp_pures
                      imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
                      imodintro; iapply Hpost; ileft
                      iexists il_val(#(.loc verLoc)), .legacy
                      isplitr; · ipureintro; rfl
                      isplitl [HidOut HcodeOut HmsgOut HdataOut]
                      · iexists outLoc; isplitr; · ipureintro; rfl
                        iframe HidOut HcodeOut HmsgOut; iexists dataVal; iframe HdataOut; iexact Hdata
                      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
                      · iexists ctxLoc; isplitr; · ipureintro; rfl
                        iframe HidCtx HreqVer Hfallback Henv Htrans
                        isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
                        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
                      iframe Hverdict
                      ipureintro; intro _ supportedCand hLists
                      have hSupEq : some supported = some supportedCand := (hSupEnsures supportedCand).2 hLists
                      injection hSupEq with hEqSup
                      subst hEqSup
                      constructor
                      · intro _ ⟨_, _, _, hM, _⟩; exact False.elim (hNoMod ⟨_, hM⟩)
                      · intro hHasMod _; exact False.elim (hNoMod hHasMod)
                    | false =>
                      wp_pures
                      wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩
                      · itrivial
                      wp_pures; wp_store; wp_store; wp_pures
                      imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
                      imodintro; iapply Hpost; ileft
                      iexists il_val(#(.loc verLoc)), (.error errRet)
                      isplitr; · ipureintro; rfl
                      isplitl [HidOut HcodeOut HmsgOut HdataOut]
                      · iexists outLoc; isplitr; · ipureintro; rfl
                        iframe HidOut HcodeOut HmsgOut; iexists dataVal; iframe HdataOut; iexact Hdata
                      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
                      · iexists ctxLoc; isplitr; · ipureintro; rfl
                        iframe HidCtx HreqVer Hfallback Henv Htrans
                        isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
                        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
                      iframe Hverdict
                      ipureintro; intro _ supportedCand hLists
                      have hSupEq : some supported = some supportedCand := (hSupEnsures supportedCand).2 hLists
                      injection hSupEq with hEqSup
                      subst hEqSup
                      constructor
                      · intro _ ⟨_, _, _, hM, _⟩; exact False.elim (hNoMod ⟨_, hM⟩)
                      · intro _ _; exact ⟨errRet, rfl⟩
              · exact False.elim hFalse
            · exact False.elim hModThrows
          | some reqStr =>
            wp_pures
            wp_apply («core-internal».types.types.UnsupportedProtocolVersionErrorData.wp_alloc) $$ [] with %errDataLoc ⟨HidED, HsupED, HreqED⟩
            · itrivial
            wp_pures; wp_store; wp_store; wp_pures
            imod «core-internal».types.types.UnsupportedProtocolVersionErrorData.toPermCells .exclusive $$ HidED HsupED HsupArr HreqED with HdataOwn
            have hUnsupCall := hUnsupportedNew il_val(#(.loc errDataLoc)) ⟨supported, reqStr⟩ (some outcomeModel.message)
            simp only [optionVal] at hUnsupCall
            wp_apply hUnsupCall $$ [HdataOwn] with %dataAfter %errRet ⟨_, -⟩
            · isplitl [HdataOwn]
              · iexact HdataOwn
              · ipureintro; trivial
            wp_pures
            have wpModern : «core-internal».shared.protocolEras.modernProtocolVersions.spec (GF := GF) :=
              «core-internal».shared.protocolEras.modernProtocolVersions.wp_proof (GF := GF)
                («core-internal».shared.protocolEras.isModernProtocolVersion.wp_proof (GF := GF)
                  («core-internal».shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION.wp_proof (GF := GF)))
            wp_apply (wpModern .frozen supLoc supported) $$ [HsupArr] with %modOutcome HmodOutcome
            · isplit
              · iexact HsupArr
              · ipureintro; trivial
            icases HmodOutcome with (⟨%modLoc, %supportedModern, %rfl, -, #HmodArr, %hModEnsures⟩ | ⟨%thrown, %rfl, -, %hModThrows⟩)
            · have hModFilter : supportedModern = supported.filter (fun candidate => decide (¬ candidate < utf16 "2026-07-28")) :=
                hModEnsures
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures; wp_load; wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              let callback : Val := il_val%
                λ version,
                  &exceptionDoThrows (
                    let t₁₈ := #(.loc modLoc);
                    let r₁₉ := &checkReference t₁₈ &(referenceTypeError (some "includes") "call");
                    match r₁₉ with
                    | injl(t₁₉) => let t₂₀ := version;
                      return: injl(&arrayIncludes t₁₉ t₂₀)
                    | injr(e) => return: injr(e))
              have hCallback : ∀ elemVal elemVer, elemVer ∈ contextModel.clientModernVersions →
                  {{ arrayAt (GF := GF) modLoc Perm.frozen.dfrac strElem supportedModern ∗ strElem elemVal elemVer }}
                    il(&callback &elemVal)
                  {{ (outcome : Val), RET outcome;
                     (⌜outcome = il_val(injl(#(.bool (decide (elemVer ∈ supportedModern)))))⌝) ∨
                     (∃ thrown, ⌜outcome = il_val(injr(&thrown))⌝ ∗ False) }} := by
                intro elemVal elemVer _
                iintro %cbPost ⟨Hmod, %hVal⟩ HcbPost
                subst hVal
                wp_rec; wp_pures
                wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                wp_pures
                wp_apply (wp_arrayIncludes (κ := List UInt16) (location := modLoc) (fraction := Perm.frozen.dfrac)
                    (elementOwn := strElem) (models := supportedModern) elemVer) $$ [Hmod] with -
                · iexact Hmod
                wp_pures; imodintro; iapply HcbPost; ileft; ipureintro; simp
              wp_apply (wp_arrayFindE (P := strElem) (ms := contextModel.clientModernVersions)
                  (g := fun ver => decide (ver ∈ supportedModern))
                  (E := fun _ => iprop(False))
                  (frame := arrayAt (GF := GF) modLoc Perm.frozen.dfrac strElem supportedModern)
                  hCallback) $$ [HcliArr HmodArr] with %findOutcome ⟨_, Hfound⟩
              · isplitl [HmodArr]
                · iexact HmodArr
                · iexact HcliArr
              icases Hfound with (⟨%mutualVal, %rfl, Hmutual⟩ | ⟨%thrown, %rfl, %hFalse⟩)
              · cases hFind : contextModel.clientModernVersions.find? (fun ver => decide (ver ∈ supportedModern)) with
                | some matchedVer =>
                  isimp only [hFind, nullable_some] at Hmutual
                  icases Hmutual with %rfl
                  wp_pures
                  wp_apply ProbeVerdict.corrective.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HverVer, HerrVer⟩
                  · itrivial
                  wp_pures; wp_store; wp_store; wp_store; wp_pures
                  imod ProbeVerdict.corrective.toPermCells permission $$ HidVer HkindVer HverVer HerrVer with Hverdict
                  imodintro; iapply Hpost; ileft
                  iexists il_val(#(.loc verLoc)), (.corrective matchedVer errRet)
                  isplitr; · ipureintro; rfl
                  isplitl [HidOut HcodeOut HmsgOut HdataOut]
                  · iexists outLoc; isplitr; · ipureintro; rfl
                    iframe HidOut HcodeOut HmsgOut; iexists dataVal; iframe HdataOut; iexact Hdata
                  isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
                  · iexists ctxLoc; isplitr; · ipureintro; rfl
                    iframe HidCtx HreqVer Hfallback Henv Htrans
                    isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
                    · ipureintro; exact ⟨hEnvValid, hTransValid⟩
                  iframe Hverdict
                  ipureintro; intro _ supportedCand hLists
                  have hSupEq : some supported = some supportedCand := (hSupEnsures supportedCand).2 hLists
                  injection hSupEq with hEqSup
                  subst hEqSup
                  constructor
                  · intro candVer hFirst
                    have hCandPred : ∀ x, decide (x ∈ supportedModern) = true ↔ x ∈ supported ∧ Intent.IsModernProtocolVersion x := by
                      intro x; simp only [decide_eq_true_eq, hModFilter, List.mem_filter, Intent.IsModernProtocolVersion]
                    have hEq := List.find?_eq_some_unique_firstShared hFind
                      (by obtain ⟨sk, rem, hSplit, hSh, hEar⟩ := hFirst; exact ⟨sk, rem, hSplit, (hCandPred candVer).2 hSh, fun e he hT => hEar e he ((hCandPred e).1 hT)⟩)
                    subst hEq; exact ⟨errRet, rfl⟩
                  · intro _ hNoShared
                    obtain ⟨hFindMem, hPredTrue⟩ := List.find?_some_mem hFind
                    simp only [decide_eq_true_eq, hModFilter, List.mem_filter, decide_eq_true_eq] at hPredTrue
                    exact False.elim (hNoShared matchedVer hFindMem hPredTrue.1 hPredTrue.2)
                | none =>
                  isimp only [hFind, nullable_none] at Hmutual
                  icases Hmutual with %rfl
                  wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures
                  wp_apply (wp_arrayLength (location := modLoc) (fraction := Perm.frozen.dfrac)
                      (elementOwn := strElem) (models := supportedModern)) $$ [HmodArr] with -
                  · iexact HmodArr
                  wp_pures
                  cases hModList : supportedModern with
                  | cons headMod tailMod =>
                    rw [show decide (((headMod :: tailMod).length : Int) ≤ 0) = false by simp [decide_eq_false_iff_not]]
                    wp_pures
                    wp_pures
                    wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩
                    · itrivial
                    wp_pures; wp_store; wp_store; wp_pures
                    imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
                    imodintro; iapply Hpost; ileft
                    iexists il_val(#(.loc verLoc)), (.error errRet)
                    isplitr; · ipureintro; rfl
                    isplitl [HidOut HcodeOut HmsgOut HdataOut]
                    · iexists outLoc; isplitr; · ipureintro; rfl
                      iframe HidOut HcodeOut HmsgOut; iexists dataVal; iframe HdataOut; iexact Hdata
                    isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
                    · iexists ctxLoc; isplitr; · ipureintro; rfl
                      iframe HidCtx HreqVer Hfallback Henv Htrans
                      isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
                      · ipureintro; exact ⟨hEnvValid, hTransValid⟩
                    iframe Hverdict
                    ipureintro; intro _ supportedCand hLists
                    have hSupEq : some supported = some supportedCand := (hSupEnsures supportedCand).2 hLists
                    injection hSupEq with hEqSup
                    subst hEqSup
                    constructor
                    · intro candVer hFirst
                      have hCandPred : ∀ x, decide (x ∈ supportedModern) = true ↔ x ∈ supported ∧ Intent.IsModernProtocolVersion x := by
                        intro x; simp only [decide_eq_true_eq, hModFilter, List.mem_filter, Intent.IsModernProtocolVersion]
                      exact False.elim (List.find?_eq_none_not_firstShared hFind
                        (by obtain ⟨sk, rem, hSplit, hSh, hEar⟩ := hFirst; exact ⟨sk, rem, hSplit, (hCandPred candVer).2 hSh, fun e he hT => hEar e he ((hCandPred e).1 hT)⟩))
                    · intro _ _; exact ⟨errRet, rfl⟩
                  | nil =>
                    simp only [List.length_nil]
                    rw [show decide (((0 : Nat) : Int) ≤ 0) = true by simp]
                    wp_pures
                    wp_pures
                    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                    wp_pures; wp_load; wp_pures
                    have hNoMod : ¬ (∃ modernVersion, modernVersion ∈ supported ∧ Intent.IsModernProtocolVersion modernVersion) := by
                      rintro ⟨mVer, hMem, hIsMod⟩
                      have hInFilter : mVer ∈ supported.filter (fun candidate => decide (¬ candidate < utf16 "2026-07-28")) :=
                        List.mem_filter.2 ⟨hMem, decide_eq_true hIsMod⟩
                      rw [← hModFilter, hModList] at hInFilter
                      cases hInFilter
                    cases hFb : contextModel.fallbackAvailable with
                    | true =>
                      wp_pures
                      wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩
                      · itrivial
                      wp_pures; wp_store; wp_pures
                      imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
                      imodintro; iapply Hpost; ileft
                      iexists il_val(#(.loc verLoc)), .legacy
                      isplitr; · ipureintro; rfl
                      isplitl [HidOut HcodeOut HmsgOut HdataOut]
                      · iexists outLoc; isplitr; · ipureintro; rfl
                        iframe HidOut HcodeOut HmsgOut; iexists dataVal; iframe HdataOut; iexact Hdata
                      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
                      · iexists ctxLoc; isplitr; · ipureintro; rfl
                        iframe HidCtx HreqVer Hfallback Henv Htrans
                        isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
                        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
                      iframe Hverdict
                      ipureintro; intro _ supportedCand hLists
                      have hSupEq : some supported = some supportedCand := (hSupEnsures supportedCand).2 hLists
                      injection hSupEq with hEqSup
                      subst hEqSup
                      constructor
                      · intro _ ⟨_, _, _, hM, _⟩; exact False.elim (hNoMod ⟨_, hM⟩)
                      · intro hHasMod _; exact False.elim (hNoMod hHasMod)
                    | false =>
                      wp_pures
                      wp_apply ProbeVerdict.error.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer, HerrVer⟩
                      · itrivial
                      wp_pures; wp_store; wp_store; wp_pures
                      imod ProbeVerdict.error.toPermCells permission $$ HidVer HkindVer HerrVer with Hverdict
                      imodintro; iapply Hpost; ileft
                      iexists il_val(#(.loc verLoc)), (.error errRet)
                      isplitr; · ipureintro; rfl
                      isplitl [HidOut HcodeOut HmsgOut HdataOut]
                      · iexists outLoc; isplitr; · ipureintro; rfl
                        iframe HidOut HcodeOut HmsgOut; iexists dataVal; iframe HdataOut; iexact Hdata
                      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
                      · iexists ctxLoc; isplitr; · ipureintro; rfl
                        iframe HidCtx HreqVer Hfallback Henv Htrans
                        isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
                        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
                      iframe Hverdict
                      ipureintro; intro _ supportedCand hLists
                      have hSupEq : some supported = some supportedCand := (hSupEnsures supportedCand).2 hLists
                      injection hSupEq with hEqSup
                      subst hEqSup
                      constructor
                      · intro _ ⟨_, _, _, hM, _⟩; exact False.elim (hNoMod ⟨_, hM⟩)
                      · intro _ _; exact ⟨errRet, rfl⟩
              · exact False.elim hFalse
            · exact False.elim hModThrows
        · exact False.elim hReqThrows
    · exact False.elim hSupThrows
  · rw [show decide (outcomeModel.code = -32022) = false by simp [hIsUnsupCode]]
    wp_pures
    wp_apply NOT_PROBE_RECOGNIZED.wp_proof $$ [] with %setLoc %setModel ⟨Hset, -⟩
    · ipureintro; trivial
    wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures
    wp_apply (wp_setHas (location := setLoc) (fraction := Perm.frozen.dfrac) (jsSet := setModel) (k := outcomeModel.code)) $$ [Hset] with Hset
    · iexact Hset
    cases (setModel.has outcomeModel.code) with
    | true =>
      wp_pures
      wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩; · itrivial
      wp_pures; wp_store; wp_pures
      imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc verLoc)), .legacy
      isplitr; · ipureintro; rfl
      isplitl [HidOut HcodeOut HmsgOut HdataOut]
      · iexists outLoc; isplitr; · ipureintro; rfl
        iframe HidOut HcodeOut HmsgOut; iexists dataVal; iframe HdataOut; iexact Hdata
      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
      · iexists ctxLoc; isplitr; · ipureintro; rfl
        iframe HidCtx HreqVer Hfallback Henv Htrans
        isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
      iframe Hverdict
      ipureintro; intro hEq; exact False.elim (hIsUnsupCode hEq)
    | false =>
      wp_pures
      wp_apply ProbeVerdict.legacy.wp_alloc $$ [] with %verLoc ⟨HidVer, HkindVer⟩; · itrivial
      wp_pures; wp_store; wp_pures
      imod ProbeVerdict.legacy.toPermCells permission $$ HidVer HkindVer with Hverdict
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc verLoc)), .legacy
      isplitr; · ipureintro; rfl
      isplitl [HidOut HcodeOut HmsgOut HdataOut]
      · iexists outLoc; isplitr; · ipureintro; rfl
        iframe HidOut HcodeOut HmsgOut; iexists dataVal; iframe HdataOut; iexact Hdata
      isplitl [HidCtx HcliField HreqVer Hfallback Henv Htrans]
      · iexists ctxLoc; isplitr; · ipureintro; rfl
        iframe HidCtx HreqVer Hfallback Henv Htrans
        isplitl [HcliField]; · iexists cliLoc; iframe HcliField; iexact HcliArr
        · ipureintro; exact ⟨hEnvValid, hTransValid⟩
      iframe Hverdict
      ipureintro; intro hEq; exact False.elim (hIsUnsupCode hEq)

theorem classifyRpcError.wp_proof
    (_wp_UNSUPPORTED_PROTOCOL_VERSION : UNSUPPORTED_PROTOCOL_VERSION.spec (GF := GF))
    (_wp_parseSupportedList : parseSupportedList.spec (GF := GF))
    (_wp_parseRequested : parseRequested.spec (GF := GF))
    (_h_new : «core-internal».types.errors.UnsupportedProtocolVersionError.new.spec (GF := GF))
    (_wp_modernProtocolVersions : «core-internal».shared.protocolEras.modernProtocolVersions.spec (GF := GF))
    (_wp_NOT_PROBE_RECOGNIZED : NOT_PROBE_RECOGNIZED.spec (GF := GF)) :
    classifyRpcError.spec (GF := GF) :=
  classifyRpcError.wp_core

end

end McpProbeClassifier.src.client.probeClassifier
