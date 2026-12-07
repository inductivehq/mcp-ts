import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.classifyRequestBody
import McpInboundClassification.Triple.src.shared.protocolEras.Triples.Defs
import McpInboundClassification.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpInboundClassification.Spec.src.shared.inboundClassification.carriesValidModernEnvelopeClaim
import McpInboundClassification.Proof.src.shared.inboundClassification.carriesValidModernEnvelopeClaim
import McpInboundClassification.Spec.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Proof.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Spec.src.shared.inboundClassification.isPlainObject
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Proof.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Spec.src.shared.envelope.requestMetaOf
import McpInboundClassification.Proof.src.shared.envelope.requestMetaOf
import McpInboundClassification.Spec.src.shared.envelope.validateEnvelopeMeta
import McpInboundClassification.Proof.src.shared.envelope.validateEnvelopeMeta
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Proof.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Spec.src.shared.envelope.envelopeClaimVersion
import McpInboundClassification.Proof.src.shared.envelope.envelopeClaimVersion
import McpInboundClassification.Spec.src.shared.inboundClassification.classificationForClaim
import McpInboundClassification.Proof.src.shared.inboundClassification.classificationForClaim
import McpInboundClassification.Triple.core.constants.Triples.Defs
import McpInboundClassification.Spec.core.constants.PROTOCOL_VERSION_META_KEY
import McpInboundClassification.Proof.core.constants.PROTOCOL_VERSION_META_KEY

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option maxHeartbeats 1600000

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in
private theorem validModernClaim_unique
    {boundary : McpInboundClassification.Intent.InboundBoundary} {params : Unknown} {c₁ c₂ : List UInt16}
    (h1 : McpInboundClassification.Intent.ValidModernClaim boundary params c₁)
    (h2 : McpInboundClassification.Intent.ValidModernClaim boundary params c₂) :
    c₁ = c₂ := by
  rcases h1 with ⟨_, me1, ⟨pe1, hEq1, hMeta1⟩, hKey1, _⟩
  rcases h2 with ⟨_, me2, ⟨pe2, hEq2, hMeta2⟩, hKey2, _⟩
  rw [hEq1] at hEq2; cases hEq2
  rw [hMeta1] at hMeta2; cases hMeta2
  rw [hKey1] at hKey2; cases hKey2
  rfl

omit [Impls] in
private theorem metaEntriesOf_unique
    {params : Unknown} {me1 me2 : List (List UInt16 × Unknown)}
    (h1 : McpInboundClassification.Intent.MetaEntriesOf params me1)
    (h2 : McpInboundClassification.Intent.MetaEntriesOf params me2) :
    me1 = me2 := by
  rcases h1 with ⟨pe1, hEq1, hMeta1⟩
  rcases h2 with ⟨pe2, hEq2, hMeta2⟩
  rw [hEq1] at hEq2; cases hEq2
  rw [hMeta1] at hMeta2; cases hMeta2
  rfl

omit [Impls] in
private theorem crb_legacy_toPerm (p : Perm) {l : Loc} {reason : List UInt16}
    {reqVer : Option (List UInt16)} (hValid : InboundLegacyRouteReason.valid reason) :
    objId (GF := GF) .exclusive l -∗
    (l .ₗ "kind") ↦ some il_val(utf16("legacy")) -∗
    (l .ₗ "reason") ↦ some il_val(#(.str16 reason)) -∗
    (l .ₗ "requestedVersion") ↦ some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) reqVer) -∗
    |==> InboundClassificationOutcome.own (GF := GF) p il_val(#(.loc l)) (.legacy reason reqVer) := by
  iintro H0 H1 H2 H3
  unfold objId
  simp only [Perm.dfrac_exclusive]
  imod cell_toPerm p $$ H0 with H0
  imod cell_toPerm p $$ H1 with H1
  imod cell_toPerm p $$ H2 with H2
  imod cell_toPerm p $$ H3 with H3
  iunfold InboundClassificationOutcome.own
  iunfold objId
  imodintro
  iexists l
  isplitr; · ipureintro; rfl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitr; · ipureintro; exact hValid
  · iexact H3

omit [Impls] in
private theorem crb_modern_req_toPerm (p : Perm) {l : Loc}
    {msg : src.types.types.JSONRPCRequest.Model} {cls : src.types.types.MessageClassification.Model}
    {wMsg wCls : Val}
    (hShape : ∃ es, msg = .object es ∧ (∃ v, es.lookup [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] = some v ∧ ∃ x, v = .string x) ∧
      (∃ val, es.lookup [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63] = some val ∧ ∃ s, val = .string s ∧ s = [0x32, 0x2E, 0x30]) ∧
      (∃ v, es.lookup [0x69, 0x64] = some v ∧ ((∃ x, v = .string x) ∨ (∃ x, v = .number x))) ∧
      msg.noForeign = true) :
    objId (GF := GF) .exclusive l -∗
    (l .ₗ "kind") ↦ some il_val(utf16("modern")) -∗
    (l .ₗ "messageKind") ↦ some il_val(utf16("request")) -∗
    (l .ₗ "message") ↦ some wMsg -∗
    unknownAt (GF := GF) wMsg msg -∗
    (l .ₗ "classification") ↦ some wCls -∗
    src.types.types.MessageClassification.own (GF := GF) .frozen wCls cls -∗
    |==> InboundClassificationOutcome.own (GF := GF) p il_val(#(.loc l)) (.modern_request msg cls) := by
  iintro H0 H1 H2 H3 #S3 H4 #S4
  unfold objId
  simp only [Perm.dfrac_exclusive]
  imod cell_toPerm p $$ H0 with H0
  imod cell_toPerm p $$ H1 with H1
  imod cell_toPerm p $$ H2 with H2
  imod cell_toPerm p $$ H3 with H3
  imod cell_toPerm p $$ H4 with H4
  iunfold InboundClassificationOutcome.own
  iunfold objId
  imodintro
  iexists l
  isplitr; · ipureintro; rfl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]
  · iexists wMsg
    isplitl [H3]; · iexact H3
    iunfold src.types.types.JSONRPCRequest.own
    isplit; · iexact S3
    ipureintro; exact hShape
  · iexists wCls
    isplitl [H4]; · iexact H4
    · iexact S4

omit [Impls] in
private theorem crb_alloc_env_wp :
    {{ True }} il(allocObj["envelope"])
    {{ l, RET il_val(#(.loc l));
       objId (GF := GF) .exclusive l ∗ (l .ₗ "envelope") ↦ some il_val(#(.int 0)) }} := by
  iintro %Φ _ HΦ
  iapply wp_allocObj _ (by decide)
  · itrivial
  iintro %l !> Hl
  iapply HΦ
  simp only [fieldCells, objId, Perm.dfrac_exclusive]
  icases Hl with ⟨H0, H1, -⟩
  iframe

omit [Impls] in
private theorem crb_alloc_missing_wp :
    {{ True }} il(allocObj["missing"])
    {{ l, RET il_val(#(.loc l));
       objId (GF := GF) .exclusive l ∗ (l .ₗ "missing") ↦ some il_val(#(.int 0)) }} := by
  iintro %Φ _ HΦ
  iapply wp_allocObj _ (by decide)
  · itrivial
  iintro %l !> Hl
  iapply HΦ
  simp only [fieldCells, objId, Perm.dfrac_exclusive]
  icases Hl with ⟨H0, H1, -⟩
  iframe

private theorem classifyRequestBody_crossCheck
    (boundary : McpInboundClassification.Intent.InboundBoundary)
    (hContract : McpInboundClassification.Intent.InboundContract (GF := GF) boundary)
    (permission : Perm) (cell header body : List UInt16) :
    {{ True }}
      il(&crossCheckMismatch #(.str16 cell) #(.str16 header) #(.str16 body) undefined)
    {{ (res₁ : Val), RET res₁;
       ((∃ (ret₁ : Val) (retM₁ : InboundLadderRejection.Model), ⌜res₁ = il_val(injl(&ret₁))⌝ ∗
        InboundLadderRejection.own (GF := GF) permission ret₁ retM₁ ∗
        ⌜McpInboundClassification.Intent.RejectsWith retM₁ 400 (-32020)⌝) ∨
       (∃ (thrown : Val), ⌜res₁ = il_val(injr(&thrown))⌝ ∗ False)) }} := by
  have hCC := crossCheckMismatch.wp_core boundary hContract permission cell header body none
  simp only [optionVal] at hCC
  iintro %Φ - HΦ
  wp_apply (hCC) $$ []
  · ipureintro; exact ⟨(fun _ hx => by cases hx), trivial⟩
  iintro %res₁ Hres₁
  iapply HΦ
  icases Hres₁ with (⟨%ret₁, %retM₁, %hr, Hown, %hens⟩ | ⟨%thrown, %hr, %hthrows⟩)
  · ileft; iexists ret₁, retM₁
    isplitr; · ipureintro; exact hr
    isplitl [Hown]; · iexact Hown
    ipureintro; exact hens
  · exact False.elim hthrows

theorem classifyRequestBody.wp_core
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF))
    (wp_isPlainObject : isPlainObject.spec (GF := GF))
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (wp_requestMetaOf : src.shared.envelope.requestMetaOf.spec (GF := GF))
    (wp_envelopeClaimVersion : src.shared.envelope.envelopeClaimVersion.spec (GF := GF))
    (wp_classificationForClaim : classificationForClaim.spec (GF := GF)) :
    classifyRequestBody.spec (GF := GF) := by
  intro boundary hContract outPerm request request₀ body body₀
  have ⟨_, _, _, _, _, _, _, _, hProtoNew, _, _, _, _, _, _, _⟩ := hContract
  iintro %post ⟨Hreq, HbodyOwn, %hBodyNF⟩ Hpost
  iunfold src.types.types.JSONRPCRequest.own at HbodyOwn
  icases HbodyOwn with ⟨#HbodyUnk, %hBodyShape⟩
  rcases hBodyShape with ⟨bodyEntries, hBodyEq, ⟨methVal, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
  subst hBodyEq
  ihave #HbodyCopy := HbodyUnk
  iunfold unknownAt at HbodyCopy
  icases HbodyCopy with ⟨%bodyLoc, %bodyVals, ⟨%rfl, %hBodyKeys⟩, -, -⟩
  iunfold InboundHttpRequest.own at Hreq
  icases Hreq with ⟨%reqLoc, %rfl, HidReq, HhttpMethod, HpvHdr, HmmHdr, HmnHdr, ⟨%wBody, HbodyField, HbodyFieldUnk⟩⟩
  have hParamsNotProto : ([0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] : List UInt16) ∉ objectPrototypeKeys := by decide
  have hMethNotProto : ([0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] : List UInt16) ∉ objectPrototypeKeys := by decide
  have hPVKeyNotProto : ([0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E] : List UInt16) ∉ objectPrototypeKeys := by decide
  have hGetMethHex : (Unknown.object bodyEntries).get [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] = .string methStr := by
    simp [Unknown.get, hMethLook]
  have hGetMeth : (Unknown.object bodyEntries).get (utf16 "method") = .string methStr := by
    simp [Unknown.get]; rw [show utf16 "method" = [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] by decide, hMethLook]; rfl
  let paramsModel := (Unknown.object bodyEntries).get [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73]
  have hParamsNF : McpInboundClassification.Intent.UnknownNoForeign paramsModel :=
    src.shared.envelope.UnknownNoForeign.get hBodyNF [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73]
  have hParamsEqUtf16 : (Unknown.object bodyEntries).get (utf16 "params") = paramsModel := by
    dsimp only [paramsModel]; rw [show utf16 "params" = [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] by decide]
  wp_rec
  wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures
  wp_apply (wp_unknownGet (v := il_val(#(.loc bodyLoc))) (es := bodyEntries) (k := [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73]) (Or.inr hParamsNotProto))
      $$ [] with %paramsVal ⟨-, #HparamsAt⟩
  · iexact HbodyUnk
  wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures
  wp_apply (wp_unknownGet_eq (v := il_val(#(.loc bodyLoc))) (es := bodyEntries) (k := [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64])
      hGetMethHex (Or.inr hMethNotProto)) $$ [] with %gotMeth ⟨-, #HgotMeth⟩
  · iexact HbodyUnk
  iunfold unknownAt at HgotMeth
  icases HgotMeth with %rfl
  wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures; wp_load; wp_pures
  wp_bind (if _ then _ else _)
  iapply (wp_wand (Φ := fun hnmVal => iprop(∃ headerNamesModern : Bool, ⌜hnmVal = il_val(#(.bool headerNamesModern))⌝ ∗
      ⌜headerNamesModern = true ↔ ∃ v, request₀.protocolVersionHeader = some v ∧ McpInboundClassification.Intent.IsModernProtocolVersion v⌝)))
  · cases hPV : request₀.protocolVersionHeader with
    | none =>
      simp only [optionVal]
      wp_pures; (try wp_if_true); wp_pures; imodintro
      iexists false
      isplitr; · ipureintro; rfl
      ipureintro; simp
    | some pvStr =>
      simp only [optionVal]
      wp_pures; (try wp_if_false); wp_pures
      wp_apply (wp_isModernProtocolVersion pvStr) $$ [] with %hnm %hModIff
      · ipureintro; trivial
      iexists hnm
      isplitr; · ipureintro; rfl
      ipureintro
      constructor
      · intro hT; exact ⟨pvStr, rfl, hModIff.1 hT⟩
      · intro ⟨v, hv, hMod⟩; cases hv; exact hModIff.2 hMod
  iintro %hnmVal ⟨%headerNamesModern, %rfl, %hHeaderModIff⟩
  wp_pures
  wp_bind (if _ then _ else _)
  iapply (wp_wand (Φ := fun initBranchOut =>
      iprop(∃ isLegacyInit : Bool, ⌜initBranchOut = il_val(injl(#(.bool isLegacyInit)))⌝ ∗
        ⌜isLegacyInit = true ↔ methStr = utf16 "initialize" ∧ ∀ claimed, ¬ McpInboundClassification.Intent.ValidModernClaim boundary paramsModel claimed⌝)))
  · by_cases hInit : methStr = [0x69, 0x6E, 0x69, 0x74, 0x69, 0x61, 0x6C, 0x69, 0x7A, 0x65]
    · rw [show decide (methStr = [0x69, 0x6E, 0x69, 0x74, 0x69, 0x61, 0x6C, 0x69, 0x7A, 0x65]) = true by simp [hInit]]
      wp_pures; (try wp_if_true); wp_pures
      wp_apply (carriesValidModernEnvelopeClaim.wp_core wp_hasEnvelopeClaim wp_envelopeClaimVersion wp_isModernProtocolVersion wp_requestMetaOf boundary hContract paramsVal paramsModel) $$ [] with %cvmOut HcvmOut
      · isplit
        · iexact HparamsAt
        · ipureintro; exact hParamsNF
      icases HcvmOut with (⟨%validMod, %rfl, -, %hCvmEns⟩ | ⟨%thrown, %rfl, -, %hCvmThrows⟩)
      · wp_pures; imodintro
        iexists (!validMod)
        isplitr; · ipureintro; rfl
        ipureintro
        have hInitUtf16 : methStr = utf16 "initialize" := by rw [hInit]; decide
        constructor
        · intro hNot; refine ⟨hInitUtf16, fun claimed hClaim => ?_⟩
          have hT : validMod = true := hCvmEns.2 ⟨claimed, hClaim⟩
          rw [hT] at hNot; cases hNot
        · intro ⟨_, hNoClaim⟩
          cases hVM : validMod
          · rfl
          · exfalso; obtain ⟨claimed, hClaim⟩ := hCvmEns.1 hVM; exact hNoClaim claimed hClaim
      · exact False.elim hCvmThrows
    · rw [show decide (methStr = [0x69, 0x6E, 0x69, 0x74, 0x69, 0x61, 0x6C, 0x69, 0x7A, 0x65]) = false by simp [hInit]]
      wp_pures; imodintro
      iexists false
      isplitr; · ipureintro; rfl
      ipureintro
      constructor
      · intro h; cases h
      · intro ⟨hEq, _⟩; exfalso; apply hInit; rw [hEq]; decide
  iintro %initBranchOut ⟨%isLegacyInit, %rfl, %hLegacyInitIff⟩
  wp_pures
  cases isLegacyInit with
  | true =>
    wp_pures; (try wp_if_true); wp_pures
    obtain ⟨hMethInit, hNoValidMod⟩ := hLegacyInitIff.1 rfl
    cases headerNamesModern with
    | true =>
      wp_pures; (try wp_if_true); wp_pures
      cases hPV : request₀.protocolVersionHeader with
      | none =>
        exfalso
        obtain ⟨v, hv, _⟩ := hHeaderModIff.1 rfl
        rw [hPV] at hv; cases hv
      | some pvStr =>
        isimp only [hPV, optionVal] at HpvHdr
        simp only [optionVal]
        wp_pures
        wp_apply (classifyRequestBody_crossCheck boundary hContract outPerm
          [0x69, 0x6E, 0x69, 0x74, 0x69, 0x61, 0x6C, 0x69, 0x7A, 0x65, 0x2D, 0x77, 0x69, 0x74, 0x68, 0x2D, 0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72]
          pvStr _) $$ [] with %rejOut HrejOut
        · itrivial
        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hFalse⟩)
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists request₀, rejVal, rejModel
          isplitr; · ipureintro; rfl
          isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
          · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
            simp only [hPV, optionVal]; iframe
          isplitl [HbodyUnk]
          · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
            ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
          isplitl [HrejOwn]
          · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
          ipureintro
          unfold classifyRequestBody.ensures
          refine ⟨rfl, fun _ _ => ⟨fun _ => hRejWith, fun hNot => False.elim (hNot (hHeaderModIff.1 rfl))⟩,
            fun _ claimed hClaim => False.elim (hNoValidMod claimed (by simpa [hParamsEqUtf16] using hClaim)),
            fun hNe => False.elim (hNe (by rw [hGetMeth, hMethInit])),
            fun hNe => False.elim (hNe (by rw [hGetMeth, hMethInit])),
            fun _ _ _ hGet hNe => False.elim (hNe (by rw [hGetMeth] at hGet; cases hGet; exact hMethInit))⟩
        · exact False.elim hFalse
    | false =>
      wp_pures; (try wp_if_false); wp_pures
      wp_bind (if _ then _ else _)
      iapply (wp_wand (Φ := fun hasPvOut => iprop(∃ hasPV : Bool, ⌜hasPvOut = il_val(injl(#(.bool hasPV)))⌝ ∗
          ⌜hasPV = true → ∃ (pLoc : Loc) (pEntries : List (List UInt16 × Unknown)) (s : List UInt16),
            paramsVal = il_val(#(.loc pLoc)) ∧ paramsModel = .object pEntries ∧
            (Unknown.object pEntries).get [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E] = .string s⌝)))
      · wp_apply (wp_isPlainObject paramsVal paramsModel) $$ [] with %isPO ⟨-, %hIsPO⟩
        · isplit
          · iexact HparamsAt
          · ipureintro; exact src.shared.envelope.UnknownNoForeign.not_foreign hParamsNF
        cases isPO with
        | false =>
          wp_pures; imodintro
          iexists false; isplitr; · ipureintro; rfl
          ipureintro; intro h; cases h
        | true =>
          obtain ⟨pEntries, hPEq⟩ := hIsPO.1 rfl
          have hPEq' : (Unknown.object bodyEntries).get [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] = .object pEntries := hPEq
          ihave #HparamsCopy := HparamsAt
          isimp only [hPEq'] at HparamsCopy
          iunfold unknownAt at HparamsCopy
          icases HparamsCopy with ⟨%pLoc, %pVals, ⟨%rfl, -⟩, -, -⟩
          wp_pures; (try wp_if_true); wp_pures
          wp_apply wp_checkReference_loc $$ [] with -; · itrivial
          wp_pures
          wp_apply (wp_unknownGet (v := il_val(#(.loc pLoc))) (es := pEntries) (k := [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]) (Or.inr hPVKeyNotProto))
              $$ [] with %pv1 ⟨-, #Hpv1⟩
          · rw [← hPEq']; iexact HparamsAt
          wp_pures
          have hPVNF : McpInboundClassification.Intent.UnknownNoForeign ((Unknown.object pEntries).get [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]) := by
            have hp : McpInboundClassification.Intent.UnknownNoForeign (.object pEntries) := by rw [← hPEq']; exact hParamsNF
            exact src.shared.envelope.UnknownNoForeign.get hp [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E]
          cases hPVM : (Unknown.object pEntries).get [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E] with
          | foreign _ => simp [hPVM, McpInboundClassification.Intent.UnknownNoForeign] at hPVNF
          | string s =>
            iunfold unknownAt at Hpv1; icases Hpv1 with %rfl
            wp_pures; imodintro
            iexists true
            isplitr
            · ipureintro; rfl
            · ipureintro; intro _; exact ⟨pLoc, pEntries, s, rfl, hPEq', hPVM⟩
          | «undefined» =>
            iunfold unknownAt at Hpv1; icases Hpv1 with %rfl
            wp_pures; imodintro; iexists false
            isplitr
            · ipureintro; rfl
            · ipureintro; intro h; cases h
          | «null» =>
            iunfold unknownAt at Hpv1; icases Hpv1 with %rfl
            wp_pures; imodintro; iexists false
            isplitr
            · ipureintro; rfl
            · ipureintro; intro h; cases h
          | bool _ =>
            iunfold unknownAt at Hpv1; icases Hpv1 with %rfl
            wp_pures; imodintro; iexists false
            isplitr
            · ipureintro; rfl
            · ipureintro; intro h; cases h
          | number _ =>
            iunfold unknownAt at Hpv1; icases Hpv1 with %rfl
            wp_pures; imodintro; iexists false
            isplitr
            · ipureintro; rfl
            · ipureintro; intro h; cases h
          | array _ =>
            iunfold unknownAt at Hpv1; icases Hpv1 with ⟨%pvLoc, %pvVals, %hPvEq, -, -⟩
            rcases hPvEq with ⟨rfl, -⟩; wp_pures; imodintro; iexists false
            isplitr
            · ipureintro; rfl
            · ipureintro; intro h; cases h
          | object _ =>
            iunfold unknownAt at Hpv1; icases Hpv1 with ⟨%pvLoc, %pvVals, %hPvEq, -, -⟩
            rcases hPvEq with ⟨rfl, -⟩; wp_pures; imodintro; iexists false
            isplitr
            · ipureintro; rfl
            · ipureintro; intro h; cases h
      iintro %hasPvOut ⟨%hasPV, %rfl, %hHasPV⟩
      wp_pures
      wp_bind (if _ then _ else _)
      iapply (wp_wand (Φ := fun reqVerOut => iprop(∃ reqVer : Option (List UInt16),
          ⌜reqVerOut = il_val(injl(&(optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) reqVer)))⌝)))
      · cases hasPV with
        | false =>
          wp_pures; imodintro; iexists none; ipureintro; rfl
        | true =>
          obtain ⟨pLoc, pEntries, s, hPVLoc, hPEq, hPVGet⟩ := hHasPV rfl
          subst hPVLoc
          wp_pures; (try wp_if_true); wp_pures
          wp_apply wp_checkReference_loc $$ [] with -; · itrivial
          wp_pures
          wp_apply (wp_unknownGet_eq (v := il_val(#(.loc pLoc))) (es := pEntries) (k := [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E])
              hPVGet (Or.inr hPVKeyNotProto)) $$ [] with %pv2 ⟨-, #Hpv2⟩
          · have hPEq' : (Unknown.object bodyEntries).get [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] = .object pEntries := hPEq
            rw [← hPEq']; iexact HparamsAt
          iunfold unknownAt at Hpv2; icases Hpv2 with %rfl
          wp_pures; imodintro; iexists (some s); ipureintro; rfl
      iintro %reqVerOut ⟨%reqVer, %rfl⟩
      wp_pures
      wp_apply InboundClassificationOutcome.legacy.wp_alloc $$ [] with %legLoc ⟨HidLeg, HkindLeg, HreasonLeg, HreqVerLeg⟩
      · itrivial
      wp_pures; wp_store; wp_store; wp_store
      have hValidInit : InboundLegacyRouteReason.valid [0x69, 0x6E, 0x69, 0x74, 0x69, 0x61, 0x6C, 0x69, 0x7A, 0x65] := by
        unfold InboundLegacyRouteReason.valid; right; left; rfl
      cases reqVer with
      | none =>
        simp only [optionVal]
        wp_pures
        have hLeg := crb_legacy_toPerm (GF := GF) outPerm (l := legLoc) (reqVer := none) hValidInit
        simp only [optionVal] at hLeg
        imod hLeg $$ HidLeg HkindLeg HreasonLeg HreqVerLeg with HoutOwn
        imodintro; iapply Hpost; ileft
        iexists request₀, il_val(#(.loc legLoc)), (.legacy [0x69, 0x6E, 0x69, 0x74, 0x69, 0x61, 0x6C, 0x69, 0x7A, 0x65] none)
        isplitr; · ipureintro; rfl
        isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
        · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
          dsimp only [optionVal]; iframe
        isplitl [HbodyUnk]
        · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
          ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
        isplitl [HoutOwn]; · iexact HoutOwn
        ipureintro
        unfold classifyRequestBody.ensures
        refine ⟨rfl, fun _ _ => ⟨fun hMod => False.elim (by have hF := hHeaderModIff.2 hMod; cases hF), fun _ => ⟨none, rfl⟩⟩,
          fun _ claimed hClaim => False.elim (hNoValidMod claimed (by simpa [hParamsEqUtf16] using hClaim)),
          fun hNe => False.elim (hNe (by rw [hGetMeth, hMethInit])),
          fun hNe => False.elim (hNe (by rw [hGetMeth, hMethInit])),
          fun _ _ _ hGet hNe => False.elim (hNe (by rw [hGetMeth] at hGet; cases hGet; exact hMethInit))⟩
      | some rv =>
        simp only [optionVal]
        wp_pures; (try wp_if_true); wp_pures; wp_store; wp_pures
        have hLeg := crb_legacy_toPerm (GF := GF) outPerm (l := legLoc) (reqVer := some rv) hValidInit
        simp only [optionVal] at hLeg
        imod hLeg $$ HidLeg HkindLeg HreasonLeg HreqVerLeg with HoutOwn
        imodintro; iapply Hpost; ileft
        iexists request₀, il_val(#(.loc legLoc)), (.legacy [0x69, 0x6E, 0x69, 0x74, 0x69, 0x61, 0x6C, 0x69, 0x7A, 0x65] (some rv))
        isplitr; · ipureintro; rfl
        isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
        · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
          dsimp only [optionVal]; iframe
        isplitl [HbodyUnk]
        · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
          ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
        isplitl [HoutOwn]; · iexact HoutOwn
        ipureintro
        unfold classifyRequestBody.ensures
        refine ⟨rfl, fun _ _ => ⟨fun hMod => False.elim (by have := hHeaderModIff.2 hMod; cases this), fun _ => ⟨some rv, rfl⟩⟩,
          fun _ claimed hClaim => False.elim (hNoValidMod claimed (by simpa [hParamsEqUtf16] using hClaim)),
          fun hNe => False.elim (hNe (by rw [hGetMeth, hMethInit])),
          fun hNe => False.elim (hNe (by rw [hGetMeth, hMethInit])),
          fun _ _ _ hGet hNe => False.elim (hNe (by rw [hGetMeth] at hGet; cases hGet; exact hMethInit))⟩
  | false =>
    wp_pures; (try wp_if_false); wp_pures
    have hNotLegInit : ¬ (methStr = utf16 "initialize" ∧ ∀ claimed, ¬ McpInboundClassification.Intent.ValidModernClaim boundary paramsModel claimed) := by
      intro h; have hT := hLegacyInitIff.2 h; cases hT
    wp_apply (wp_hasEnvelopeClaim paramsVal paramsModel) $$ [] with %hasOut HhasOut
    · isplit
      · iexact HparamsAt
      · ipureintro; exact hParamsNF
    icases HhasOut with (⟨%hasClaim, %rfl, -, %hHasEns⟩ | ⟨%thrown, %rfl, -, %hHasThrows⟩)
    · wp_pures
      cases hasClaim with
      | true =>
        wp_pures; (try wp_if_true); wp_pures
        have hHasClaim : McpInboundClassification.Intent.HasClaim paramsModel := hHasEns.1 rfl
        wp_apply (wp_requestMetaOf paramsVal paramsModel) $$ [] with %metaOut HmetaOut
        · isplit
          · iexact HparamsAt
          · ipureintro; exact hParamsNF
        icases HmetaOut with (⟨%metaVal, %metaOpt, %rfl, -, HmetaNullable, %hMetaEns⟩ | ⟨%thrown, %rfl, -, %hMetaThrows⟩)
        · cases metaOpt with
          | none =>
            exfalso
            obtain ⟨me, hME, _⟩ := hHasClaim
            rcases hMetaEns with ⟨_, hNone, _⟩ | ⟨_, hNoME⟩
            · cases hNone
            · exact hNoME me hME
          | some metaModel =>
            rcases hMetaEns with ⟨metaEntries, hSome, hMetaEntriesOf⟩ | ⟨hNone, _⟩
            · cases hSome
              isimp only [nullable_some] at HmetaNullable
              icases HmetaNullable with #HmetaAt
              ihave #HmetaCopy := HmetaAt
              iunfold unknownAt at HmetaCopy
              icases HmetaCopy with ⟨%metaLoc, %metaVals, ⟨%rfl, -⟩, -, -⟩
              wp_pures; (try wp_if_false); wp_pures
              wp_apply (src.shared.envelope.validateEnvelopeMeta.wp_core boundary hContract .frozen il_val(#(.loc metaLoc)) (.object metaEntries))
                $$ [] with %issuesOut HissuesOut
              · isplit
                · iexact HmetaAt
                · ipureintro; trivial
              icases HissuesOut with (⟨%issuesLoc, %issuesModel, %rfl, -, #HissuesArr, %hIssuesEns⟩ | ⟨%thrown, %rfl, -, %hIssuesThrows⟩)
              · wp_pures
                wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                wp_pures
                cases hIss : issuesModel with
                | cons i0 rest =>
                  have hGet0 : getIndex? (i0 :: rest) 0 = some i0 := by simp [getIndex?]
                  have hArr0 : arrayAt (GF := GF) issuesLoc Perm.frozen.dfrac (src.wire.codec.EnvelopeIssue.own .frozen) (i0 :: rest) =
                      arrayAt (GF := GF) issuesLoc Perm.frozen.dfrac (src.wire.codec.EnvelopeIssue.own .frozen) issuesModel := by rw [hIss]
                  wp_apply (wp_arrayGet (location := issuesLoc) (fraction := Perm.frozen.dfrac)
                      (P := src.wire.codec.EnvelopeIssue.own .frozen) (ms := i0 :: rest) hGet0)
                      $$ [HissuesArr] with %i0Val ⟨_, #Hi0Own⟩
                  · rw [← hIss]; iexact HissuesArr
                  ihave #Hi0Copy := Hi0Own
                  iunfold src.wire.codec.EnvelopeIssue.own at Hi0Copy
                  icases Hi0Copy with ⟨%i0Loc, %rfl, -, Hi0Key, Hi0Prob⟩
                  wp_pures; (try wp_if_true); wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures; wp_load; wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures; wp_load; wp_pures
                  wp_apply crb_alloc_env_wp $$ [] with %o₂ ⟨Ho₂Id, Ho₂Env⟩
                  · itrivial
                  wp_pures; wp_store; wp_pures
                  wp_apply (hProtoNew (-32602)
                    ([0x49, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x5F, 0x6D, 0x65, 0x74, 0x61, 0x20, 0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65, 0x20, 0x66, 0x6F, 0x72, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x72, 0x65, 0x76, 0x69, 0x73, 0x69, 0x6F, 0x6E, 0x20, 0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38, 0x3A, 0x20] ++ i0.key ++ [0x3A, 0x20] ++ i0.problem)
                    il_val(#(.loc o₂)) (Unknown.foreign il_val(#(.loc o₂))))
                      $$ [] with %errVal ⟨-, %hErrCode, -, -, %hErrNN, %hErrNU⟩
                  · isplit
                    · iunfold unknownAt; ipureintro; rfl
                    · ipureintro; trivial
                  wp_pures
                  have hRungEnv : InboundValidationRung.valid [0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65] := by
                    unfold InboundValidationRung.valid; right; right; right; left; rfl
                  wp_apply (rejection.wp_core boundary hContract outPerm
                    [0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65]
                    [0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65, 0x2D, 0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64]
                    400 errVal true) $$ [] with %rejOut HrejOut
                  · ipureintro; exact ⟨hRungEnv, hErrNN, hErrNU⟩
                  icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
                  · wp_pures; imodintro; iapply Hpost; ileft
                    iexists request₀, rejVal, rejModel
                    isplitr; · ipureintro; rfl
                    isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
                    · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                      iframe
                    isplitl [HbodyUnk]
                    · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
                      ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                    isplitl [HrejOwn]
                    · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
                    ipureintro
                    dsimp only [rejection.ensures] at hRejEns
                    have hRejWith : McpInboundClassification.Intent.RejectsWith rejModel 400 (-32602) := by
                      rw [hRejEns, hErrCode]; exact ⟨_, _, _, _, true, rfl⟩
                    have hNonEmpty : boundary.envelopeIssues (.object metaEntries) ≠ [] := by
                      rw [← hIssuesEns, hIss]; intro h; cases h
                    unfold classifyRequestBody.ensures
                    refine ⟨rfl,
                      fun hInit _ => False.elim (by
                        apply hNotLegInit
                        refine ⟨by rw [hGetMeth] at hInit; cases hInit; rfl, fun c hC => ?_⟩
                        rcases hC with ⟨_, me', hME', _, hEmpty'⟩
                        have hEq := metaEntriesOf_unique hMetaEntriesOf (by simpa [hParamsEqUtf16] using hME')
                        subst hEq; exact hNonEmpty hEmpty'),
                      fun _ claimed hClaim => ⟨(fun r rv h => by rw [hRejEns] at h; cases h), (fun _ _ => False.elim (by
                        rcases hClaim with ⟨_, me', hME', _, hEmpty'⟩
                        have hEq := metaEntriesOf_unique hMetaEntriesOf (by simpa [hParamsEqUtf16] using hME')
                        subst hEq; exact hNonEmpty hEmpty'))⟩,
                      fun _ _ _ _ _ => hRejWith,
                      fun _ hNo => False.elim (hNo (by simpa [hParamsEqUtf16] using hHasClaim)),
                      fun _ _ me' _ _ hME' _ hEmpty' _ => False.elim (by
                        have hEq := metaEntriesOf_unique hMetaEntriesOf (by simpa [hParamsEqUtf16] using hME')
                        subst hEq; exact hNonEmpty hEmpty')⟩
                  · exact False.elim hRejThrows
                | nil =>
                  have hGetNone : getIndex? ([] : List src.wire.codec.EnvelopeIssue.Model) 0 = none := by simp [getIndex?]
                  wp_apply (wp_arrayGet_undefined (location := issuesLoc) (fraction := Perm.frozen.dfrac)
                      (P := src.wire.codec.EnvelopeIssue.own .frozen) (ms := []) hGetNone) $$ [] with -
                  · rw [← hIss]; iexact HissuesArr
                  wp_pures; (try wp_if_false); wp_pures
                  have hIssuesEmpty : boundary.envelopeIssues (.object metaEntries) = [] := by
                    rw [← hIssuesEns, hIss]
                  wp_apply (wp_envelopeClaimVersion paramsVal paramsModel) $$ [] with %cvOut HcvOut
                  · isplit
                    · iexact HparamsAt
                    · ipureintro; exact hParamsNF
                  icases HcvOut with (⟨%claimedOpt, %rfl, -, %hClaimEns⟩ | ⟨%thrown, %rfl, -, %hClaimThrows⟩)
                  · wp_pures
                    -- Step A: `pvChk` (`headerVersion ≠ undefined ∧ claimedVersion ≠ undefined ∧ headerVersion ≠ claimedVersion`)
                    wp_bind (if _ then _ else _)
                    iapply (wp_wand (Φ := fun pvChk => iprop((⌜pvChk = executeVal⌝ ∗
                        ⌜∀ c, claimedOpt = some c → ∀ v, request₀.protocolVersionHeader = some v → v = c⌝) ∨
                        (∃ rVal rMod, ⌜pvChk = returnVal (il_val(injl(&rVal)))⌝ ∗
                          InboundLadderRejection.own outPerm rVal rMod ∗
                          ⌜McpInboundClassification.Intent.RejectsWith rMod 400 (-32020)⌝ ∗
                          ⌜request₀.protocolVersionHeader ≠ none⌝))))
                    · cases hPV : request₀.protocolVersionHeader with
                      | none =>
                        simp only [optionVal]
                        wp_pures; (try wp_if_false); wp_pures; imodintro; ileft
                        isplitr; · ipureintro; rfl
                        ipureintro; intro _ _ v hv; cases hv
                      | some pvStr =>
                        simp only [optionVal]
                        cases hClaimOpt : claimedOpt with
                        | none =>
                          wp_pures; (try wp_if_false); wp_pures; imodintro; ileft
                          isplitr; · ipureintro; rfl
                          ipureintro; intro c hc; cases hc
                        | some claimed =>
                          wp_pures; (try wp_if_true); wp_pures
                          by_cases hPVEq : pvStr = claimed
                          · subst hPVEq
                            rw [show decide (pvStr = pvStr) = true by simp]
                            wp_pures; (try wp_if_false); wp_pures; imodintro; ileft
                            isplitr; · ipureintro; rfl
                            ipureintro; intro c hc v hv
                            cases hc; cases hv; rfl
                          · rw [show decide (pvStr = claimed) = false by simp [hPVEq]]
                            wp_pures; (try wp_if_true); wp_pures
                            wp_apply (classifyRequestBody_crossCheck boundary hContract outPerm
                              [0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x62, 0x6F, 0x64, 0x79, 0x2D, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x2D, 0x6D, 0x69, 0x73, 0x6D, 0x61, 0x74, 0x63, 0x68]
                              pvStr _) $$ [] with %rejOut HrejOut
                            · itrivial
                            icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hFalse⟩)
                            · wp_pures; imodintro; iright
                              iexists rejVal, rejModel; isplitr; · ipureintro; rfl
                              isplitl [HrejOwn]; · iexact HrejOwn
                              ipureintro; refine ⟨hRejWith, by simp⟩
                            · exact False.elim hFalse
                    iintro %pvChk HpvChk
                    icases HpvChk with (⟨%rfl, %hPVAgree⟩ | ⟨%rVal, %rMod, %rfl, HrejOwn, %hRejWith, %hPVNe⟩)
                    · wp_pures
                      -- Step B: evaluate `r₆₀` (`mcpMethodHeader ≠ undefined && mcpMethodHeader ≠ method`) via `wp_bind`
                      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                      wp_pures; wp_load; wp_pures
                      wp_bind (if _ then _ else _)
                      iapply (wp_wand (Φ := fun mmBoolOut => iprop(
                          reqLoc .ₗ "mcpMethodHeader" ↦{Perm.exclusive.dfrac}
                            some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.mcpMethodHeader) ∗
                          ∃ b : Bool, ⌜mmBoolOut = il_val(injl(#(.bool b)))⌝ ∗
                            ⌜(b = false → ∀ v, request₀.mcpMethodHeader = some v → v = methStr) ∧
                             (b = true → ∃ v, request₀.mcpMethodHeader = some v ∧ v ≠ methStr)⌝))) $$ [HmmHdr]
                      · cases hMM : request₀.mcpMethodHeader with
                        | none =>
                          simp only [optionVal]
                          wp_pures; (try wp_if_false); wp_pures; imodintro
                          isplitl [HmmHdr]
                          · (try simp only [optionVal]); iexact HmmHdr
                          · iexists false
                            isplitr; · ipureintro; rfl
                            ipureintro
                            exact ⟨(fun _ v hv => by cases hv), (fun h => by cases h)⟩
                        | some mmStr =>
                          (try simp only [optionVal])
                          wp_pures; (try wp_if_true); wp_pures
                          wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                          wp_pures; wp_load; wp_pures
                          (try simp only [hMM, optionVal])
                          imodintro
                          isplitl [HmmHdr]
                          · (try simp only [optionVal]); iexact HmmHdr
                          · iexists !(decide (mmStr = methStr))
                            isplitr; · ipureintro; rfl
                            ipureintro
                            by_cases hMMEq : mmStr = methStr
                            · simp only [hMMEq, _root_.decide_true, Bool.not_true]
                              exact ⟨(fun _ v hv => by cases hv; rfl), (fun h => by cases h)⟩
                            · simp only [hMMEq, _root_.decide_false, Bool.not_false]
                              exact ⟨(fun h => by cases h), (fun _ => ⟨mmStr, rfl, hMMEq⟩)⟩
                      iintro %mmBoolOut ⟨HmmHdr, %b, %rfl, %hbFalse, %hbTrue⟩
                      wp_pures
                      cases b with
                      | true =>
                        obtain ⟨mmStr, hMM, hMMEq⟩ := hbTrue rfl
                        wp_pures; (try wp_if_true); wp_pures
                        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                        wp_pures; wp_load; wp_pures
                        (try simp only [hMM, optionVal])
                        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                        wp_pures; wp_load; wp_pures
                        (try simp only [hMM, optionVal])
                        wp_apply (classifyRequestBody_crossCheck boundary hContract outPerm
                          [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x6D, 0x69, 0x73, 0x6D, 0x61, 0x74, 0x63, 0x68]
                          mmStr _) $$ [] with %rejOut HrejOut
                        · itrivial
                        icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hFalse⟩)
                        · wp_pures; imodintro; iapply Hpost; ileft
                          iexists request₀, rejVal, rejModel
                          isplitr; · ipureintro; rfl
                          isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
                          · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                            (try simp only [hMM, optionVal]); iframe
                          isplitl [HbodyUnk]
                          · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
                            ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                          isplitl [HrejOwn]
                          · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
                          ipureintro
                          unfold classifyRequestBody.ensures
                          refine ⟨rfl,
                            fun hInit hNo => False.elim (by
                              apply hNotLegInit
                              exact ⟨by rw [hGetMeth] at hInit; cases hInit; rfl, fun c hC => hNo c (by simpa [hParamsEqUtf16] using hC)⟩),
                            fun _ _ _ => ⟨(fun r rv h => by rcases hRejWith with ⟨_, _, _, _, _, rfl⟩; cases h),
                              (fun _ hMMNone => by rw [hMM] at hMMNone; cases hMMNone)⟩,
                            fun _ _ me' hME' hNE => False.elim (by
                              have hEq := metaEntriesOf_unique hMetaEntriesOf (by simpa [hParamsEqUtf16] using hME')
                              subst hEq; exact hNE hIssuesEmpty),
                            fun _ hNo => False.elim (hNo (by simpa [hParamsEqUtf16] using hHasClaim)),
                            fun _ _ _ _ _ _ _ _ _ => hRejWith⟩
                        · exact False.elim hFalse
                      | false =>
                        wp_pures; (try wp_if_false); wp_pures
                        have hMMAgree : ∀ v, request₀.mcpMethodHeader = some v → v = methStr := hbFalse rfl
                        -- Step C: allocate `modern_request`, store 3 fields, evaluate `classificationForClaim`, store 4th field
                        wp_bind (allocObj["kind", "messageKind", "message", "classification"])
                        wp_apply InboundClassificationOutcome.modern_request.wp_alloc $$ []
                          with %mrLoc ⟨HidMR, HkindMR, HmkMR, HmsgMR, HclsMR⟩
                        · itrivial
                        wp_pures; wp_store; wp_store; wp_store; wp_pures
                        wp_apply (wp_classificationForClaim .frozen claimedOpt) $$ [] with %clsVal %clsModel ⟨HclsOwn, %hClsEns⟩
                        · ipureintro; trivial
                        wp_pures; wp_store; wp_pures
                        have hShape : ∃ es, Unknown.object bodyEntries = .object es ∧
                            (∃ v, es.lookup [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] = some v ∧ ∃ x, v = .string x) ∧
                            (∃ val, es.lookup [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63] = some val ∧ ∃ s, val = .string s ∧ s = [0x32, 0x2E, 0x30]) ∧
                            (∃ v, es.lookup [0x69, 0x64] = some v ∧ ((∃ x, v = .string x) ∨ (∃ x, v = .number x))) ∧
                            (Unknown.object bodyEntries).noForeign = true :=
                          ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId.1, hId.2⟩
                        imod (crb_modern_req_toPerm outPerm (l := mrLoc) (msg := .object bodyEntries) (cls := clsModel)
                          (wMsg := il_val(#(.loc bodyLoc))) (wCls := clsVal) hShape)
                          $$ HidMR HkindMR HmkMR HmsgMR HbodyUnk HclsMR HclsOwn with HoutOwn
                        imodintro; iapply Hpost; ileft
                        iexists request₀, il_val(#(.loc mrLoc)), (.modern_request (.object bodyEntries) clsModel)
                        isplitr; · ipureintro; rfl
                        isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
                        · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                          dsimp only [optionVal]; iframe
                        isplitl [HbodyUnk]
                        · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
                          ipureintro; exact hShape
                        isplitl [HoutOwn]; · iexact HoutOwn
                        ipureintro
                        unfold classifyRequestBody.ensures
                        refine ⟨rfl,
                          fun hInit hNo => False.elim (by
                            apply hNotLegInit
                            exact ⟨by rw [hGetMeth] at hInit; cases hInit; rfl, fun c hC => hNo c (by simpa [hParamsEqUtf16] using hC)⟩),
                          fun _ claimed' hClaim' => ?_,
                          fun _ _ me' hME' hNE => False.elim (by
                            have hEq := metaEntriesOf_unique hMetaEntriesOf (by simpa [hParamsEqUtf16] using hME')
                            subst hEq; exact hNE hIssuesEmpty),
                          fun _ hNo => False.elim (hNo (by simpa [hParamsEqUtf16] using hHasClaim)),
                          fun method' claimed' me' hMethGet _ hME' hKey' _ hDis => False.elim (by
                            have hEqM : method' = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
                            subst hEqM
                            have hC2 : McpInboundClassification.Intent.ClaimedVersion paramsModel claimed' :=
                              ⟨me', by simpa [hParamsEqUtf16] using hME', hKey'⟩
                            have hSome : claimedOpt = some claimed' := (hClaimEns claimed').2 hC2
                            rcases hDis with ⟨v, hv, hNe⟩ | ⟨v, hv, hNe⟩
                            · exact hNe (hPVAgree claimed' hSome v hv)
                            · exact hNe (hMMAgree v hv))⟩
                        · refine ⟨(fun r rv h => by cases h), (fun _ _ => ?_)⟩
                          rcases hClaim' with ⟨hMod', me', hME', hKey', _⟩
                          have hC2 : McpInboundClassification.Intent.ClaimedVersion paramsModel claimed' :=
                            ⟨me', by simpa [hParamsEqUtf16] using hME', hKey'⟩
                          have hSome : claimedOpt = some claimed' := (hClaimEns claimed').2 hC2
                          have hEqCls := (hClsEns.2 claimed' hSome).1 hMod'
                          dsimp only at hEqCls; rw [hEqCls]
                    · wp_pures; imodintro; iapply Hpost; ileft
                      iexists request₀, rVal, rMod
                      isplitr; · ipureintro; rfl
                      isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
                      · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                        iframe
                      isplitl [HbodyUnk]
                      · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
                        ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                      isplitl [HrejOwn]
                      · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
                      ipureintro
                      unfold classifyRequestBody.ensures
                      refine ⟨rfl,
                        fun hInit hNo => False.elim (by
                          apply hNotLegInit
                          exact ⟨by rw [hGetMeth] at hInit; cases hInit; rfl, fun c hC => hNo c (by simpa [hParamsEqUtf16] using hC)⟩),
                        fun _ _ _ => ⟨(fun r rv h => by rcases hRejWith with ⟨_, _, _, _, _, rfl⟩; cases h),
                          (fun hPVNone _ => False.elim (hPVNe hPVNone))⟩,
                        fun _ _ me' hME' hNE => False.elim (by
                          have hEq := metaEntriesOf_unique hMetaEntriesOf (by simpa [hParamsEqUtf16] using hME')
                          subst hEq; exact hNE hIssuesEmpty),
                        fun _ hNo => False.elim (hNo (by simpa [hParamsEqUtf16] using hHasClaim)),
                        fun _ _ _ _ _ _ _ _ _ => hRejWith⟩
                  · exact False.elim hClaimThrows
              · exact False.elim hIssuesThrows
            · cases hNone
        · exact False.elim hMetaThrows
      | false =>
        wp_pures; (try wp_if_false); wp_pures
        have hNotHas : ¬ McpInboundClassification.Intent.HasClaim paramsModel := fun h => by
          have hT := hHasEns.2 h; cases hT
        have hNoValidFromNotHas : ∀ c, ¬ McpInboundClassification.Intent.ValidModernClaim boundary paramsModel c := by
          intro c hC; rcases hC with ⟨_, me', hME', hKey', _⟩; exact hNotHas ⟨me', hME', by rw [hKey']; rfl⟩
        cases headerNamesModern with
        | true =>
          wp_pures; (try wp_if_true); wp_pures
          cases hPV : request₀.protocolVersionHeader with
          | none =>
            exfalso; obtain ⟨v, hv, _⟩ := hHeaderModIff.1 rfl; rw [hPV] at hv; cases hv
          | some pvStr =>
            isimp only [hPV, optionVal] at HpvHdr
            wp_apply (wp_requestMetaOf paramsVal paramsModel) $$ [] with %metaOut HmetaOut
            · isplit
              · iexact HparamsAt
              · ipureintro; exact hParamsNF
            icases HmetaOut with (⟨%metaVal, %metaOpt, %rfl, -, HmetaNullable, %hMetaEns⟩ | ⟨%thrown, %rfl, -, %hMetaThrows⟩)
            · wp_pures
              ihave #HmetaFact : iprop(
                  (⌜metaOpt = none⌝ ∗ ⌜metaVal = il_val(undefined)⌝) ∨
                  (∃ (metaLoc : Loc) (metaEntries : List (List UInt16 × Unknown)),
                    ⌜metaOpt = some (.object metaEntries)⌝ ∗
                    ⌜metaVal = il_val(#(.loc metaLoc))⌝ ∗
                    unknownAt (GF := GF) il_val(#(.loc metaLoc)) (.object metaEntries))) $$ [HmetaNullable]
              · cases metaOpt with
                | none =>
                  iunfold nullable at HmetaNullable
                  icases HmetaNullable with %rfl
                  ileft; isplit <;> ipureintro <;> rfl
                | some metaModel =>
                  rcases hMetaEns with ⟨metaEntries, hSome, _⟩ | ⟨hNone, _⟩
                  · cases hSome
                    isimp only [nullable_some] at HmetaNullable
                    icases HmetaNullable with #HmetaAt
                    ihave #HmetaCopy := HmetaAt
                    iunfold unknownAt at HmetaCopy
                    icases HmetaCopy with ⟨%metaLoc, %metaVals, ⟨%rfl, -⟩, -, -⟩
                    iright; iexists metaLoc, metaEntries
                    isplitr; · ipureintro; rfl
                    isplitr; · ipureintro; rfl
                    · iexact HmetaAt
                  · cases hNone
              wp_bind (&src.shared.envelope.validateEnvelopeMeta _)
              iapply (wp_wand (Φ := fun issuesOut => iprop(∃ (issuesLoc : Loc) (issuesModel : List src.wire.codec.EnvelopeIssue.Model),
                  ⌜issuesOut = il_val(injl(#(.loc issuesLoc)))⌝ ∗
                  arrayAt (GF := GF) issuesLoc Perm.frozen.dfrac (src.wire.codec.EnvelopeIssue.own .frozen) issuesModel)))
              · icases HmetaFact with (⟨%hOptNone, %rfl⟩ | ⟨%metaLoc, %metaEntries, %hOptSome, %rfl, #HmetaAt⟩)
                · wp_pures; (try wp_if_true); wp_pures
                  wp_alloc emptyLoc with HemptyCell
                  ihave HemptyList : unknownList (GF := GF) [] ([] : List Unknown) $$ []
                  · iunfold unknownList; ipureintro; trivial
                  have hEmptyObj := unknownAt_object_intro (GF := GF) (cell := emptyLoc) (entries := []) (values := []) (by decide)
                  simp only [Unknown.entryVals, listVal, List.map] at hEmptyObj
                  imod hEmptyObj $$ HemptyCell HemptyList with #Hempty
                  wp_pures
                  wp_apply (src.shared.envelope.validateEnvelopeMeta.wp_core boundary hContract .frozen il_val(#(.loc emptyLoc)) (.object []))
                    $$ [] with %issuesOut HissuesOut
                  · isplit
                    · iexact Hempty
                    · ipureintro; trivial
                  icases HissuesOut with (⟨%issuesLoc, %issuesModel, %rfl, -, #HissuesArr, -⟩ | ⟨%thrown, %rfl, -, %hIssuesThrows⟩)
                  · iexists issuesLoc, issuesModel
                    isplitr
                    · ipureintro; rfl
                    · iexact HissuesArr
                  · exact False.elim hIssuesThrows
                · wp_pures; (try wp_if_false); wp_pures
                  wp_apply (src.shared.envelope.validateEnvelopeMeta.wp_core boundary hContract .frozen il_val(#(.loc metaLoc)) (.object metaEntries))
                    $$ [] with %issuesOut HissuesOut
                  · isplit
                    · iexact HmetaAt
                    · ipureintro; trivial
                  icases HissuesOut with (⟨%issuesLoc, %issuesModel, %rfl, -, #HissuesArr, -⟩ | ⟨%thrown, %rfl, -, %hIssuesThrows⟩)
                  · iexists issuesLoc, issuesModel
                    isplitr
                    · ipureintro; rfl
                    · iexact HissuesArr
                  · exact False.elim hIssuesThrows
              iintro %issuesOut ⟨%issuesLoc, %issuesModel, %rfl, #HissuesArr⟩
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -; · itrivial
              wp_pures
              let filtPred : src.wire.codec.EnvelopeIssue.Model → Bool := fun issue =>
                decide (issue.problem = [0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67])
              wp_apply (wp_arrayFilterE (l := issuesLoc) (dq := Perm.frozen.dfrac) (P := src.wire.codec.EnvelopeIssue.own .frozen) (ms := issuesModel) (g := filtPred)
                  (E := fun _ => iprop(False)) iprop(True) (fun issueVal issueModel _ => by
                iintro %post ⟨-, #Hissue⟩ Hpost
                iunfold src.wire.codec.EnvelopeIssue.own at Hissue
                icases Hissue with ⟨%issueLoc, %rfl, -, HissueKey, HissueProb⟩
                wp_rec; wp_pures
                wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                wp_pures; wp_load; wp_pures; imodintro; iapply Hpost
                ileft; ipureintro; rfl)) $$ [HissuesArr] with %filtOut ⟨-, HfiltRes⟩
              · isplitr; · itrivial
                · iexact HissuesArr
              icases HfiltRes with (⟨%filtLoc, %rfl, HfiltArr⟩ | ⟨%thrown, %rfl, %hFalse⟩)
              · wp_pures
                wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                wp_pures
                wp_apply (wp_arrayMapE (l := filtLoc) (dq := DFrac.own 1) (P := src.wire.codec.EnvelopeIssue.own .frozen) (ms := issuesModel.filter filtPred) (Q := strElem)
                    (g := fun issue => issue.key) (E := fun _ => iprop(False)) iprop(True)
                    (fun issueVal issueModel _ => by
                  iintro %post ⟨-, #Hissue⟩ Hpost
                  iunfold src.wire.codec.EnvelopeIssue.own at Hissue
                  icases Hissue with ⟨%issueLoc, %rfl, -, HissueKey, HissueProb⟩
                  wp_rec; wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures; wp_load; wp_pures; imodintro; iapply Hpost
                  ileft; iexists il_val(#(.str16 issueModel.key))
                  isplitr; · ipureintro; rfl
                  ipureintro; rfl)) $$ [HfiltArr] with %mapOut ⟨-, HmapRes⟩
                · isplitr; · itrivial
                  · iexact HfiltArr
                icases HmapRes with (⟨%mapLoc, %rfl, HmapArr⟩ | ⟨%thrown, %rfl, %hFalse⟩)
                · wp_pures
                  wp_bind (if _ then _ else _)
                  iapply (wp_wand (Φ := fun missOut => iprop(∃ (missLoc : Loc) (missList : List (List UInt16)),
                      ⌜missOut = il_val(injl(#(.loc missLoc)))⌝ ∗
                      arrayAt (GF := GF) missLoc (DFrac.own 1) strElem missList))) $$ [HmapArr]
                  · icases HmetaFact with (⟨%hOptNone, %rfl⟩ | ⟨%metaLoc, %metaEntries, %hOptSome, %rfl, #HmetaAt⟩)
                    · wp_pures; (try wp_if_true); wp_pures
                      wp_apply (wp_arrayLit [il_val(utf16("_meta"))] (P := strElem)
                        (ms := [utf16 "_meta"])) $$ [] with %missLoc HmissArr
                      · simp only [bigSepL2]; ipureintro; exact ⟨rfl, trivial⟩
                      wp_pures; imodintro; iexists missLoc, [utf16 "_meta"]
                      isplitr
                      · ipureintro; rfl
                      · iexact HmissArr
                    · wp_pures; (try wp_if_false); wp_pures
                      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                      wp_pures
                      wp_apply wp_arrayLength $$ [HmapArr] with HmapArr
                      · iexact HmapArr
                      wp_pures
                      by_cases hLenLE : (((issuesModel.filter filtPred).map (fun issue => issue.key)).length : Int) ≤ 0
                      · rw [decide_eq_true hLenLE]
                        wp_pures; (try wp_if_false); wp_pures
                        wp_bind (&core.constants.PROTOCOL_VERSION_META_KEY #())
                        wp_apply core.constants.PROTOCOL_VERSION_META_KEY.wp_proof $$ [] with %pvKey ⟨%hPvKeyEq, -⟩
                        · ipureintro; trivial
                        wp_pures
                        wp_apply (wp_arrayLit [il_val(#(.str16 pvKey))] (P := strElem) (ms := [pvKey])) $$ [] with %missLoc HmissArr
                        · simp only [bigSepL2]; ipureintro; exact ⟨rfl, trivial⟩
                        wp_pures; imodintro; iexists missLoc, [pvKey]
                        isplitr
                        · ipureintro; rfl
                        · iexact HmissArr
                      · rw [decide_eq_false hLenLE]
                        wp_pures; (try wp_if_true); wp_pures
                        imodintro; iexists mapLoc, ((issuesModel.filter filtPred).map (fun issue => issue.key))
                        isplitr
                        · ipureintro; rfl
                        · iexact HmapArr
                  iintro %missOut ⟨%missLoc, %missList, %rfl, HmissArr⟩
                  wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures
                  wp_apply (wp_arrayJoin (elementOwn := strElem) [0x2C, 0x20]) $$ [HmissArr] with HmissArr
                  · iexact HmissArr
                  wp_pures
                  wp_apply (wp_arrayCopy (location := missLoc) (fraction := (DFrac.own 1)) (P := strElem) (ms := missList))
                    $$ [HmissArr] with %copyLoc ⟨_, HcopyArr⟩
                  · iexact HmissArr
                  imod (arrayAt_toPerm .frozen) $$ HcopyArr with HcopyArr
                  isimp only [Perm.dfrac_frozen] at HcopyArr
                  ihave #HcopyArrUnk := src.shared.envelope.arrayAt_strElem_to_unknownAt $$ HcopyArr
                  wp_pures
                  let missingEntries : List (List UInt16 × Unknown) :=
                    [(utf16 "missing", .array (missList.map Unknown.string))]
                  wp_apply (wp_objectLit (GF := GF) (es := missingEntries) (ws := [il_val(#(.loc copyLoc))])
                    (by simp only [missingEntries, List.map_cons, List.map_nil]; decide) ?_) $$ []
                  · rfl
                  · simp only [missingEntries, List.map_cons, List.map_nil, unknownList]
                    isplitl []
                    · iexact HcopyArrUnk
                    · itrivial
                  iintro %o₅ #Ho₅Unk
                  wp_pures
                  let envEntries : List (List UInt16 × Unknown) :=
                    [(utf16 "envelope", .object missingEntries)]
                  wp_apply (wp_objectLit (GF := GF) (es := envEntries) (ws := [il_val(#(.loc o₅))])
                    (by simp only [envEntries, List.map_cons, List.map_nil]; decide) ?_) $$ []
                  · rfl
                  · simp only [envEntries, List.map_cons, List.map_nil, unknownList]
                    isplitl []
                    · iexact Ho₅Unk
                    · itrivial
                  iintro %o₄ #Ho₄Unk
                  wp_pures
                  have ⟨_, _, _, _, _, _, _, _, hProtoNew, _, _, _, _, _, _, _⟩ := hContract
                  wp_apply (hProtoNew (-32602) _ il_val(#(.loc o₄)) (.object envEntries))
                    $$ [] with %errVal ⟨-, %hErrCode, -, -, %hErrNN, %hErrNU⟩
                  · isplit
                    · iexact Ho₄Unk
                    · ipureintro; trivial
                  wp_pures
                  have hRungEnv : InboundValidationRung.valid [0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65] := by
                    unfold InboundValidationRung.valid; right; right; right; left; rfl
                  wp_apply (rejection.wp_core boundary hContract outPerm
                    [0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65]
                    [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x77, 0x69, 0x74, 0x68, 0x6F, 0x75, 0x74, 0x2D, 0x63, 0x6C, 0x61, 0x69, 0x6D]
                    400 errVal true) $$ [] with %rejOut HrejOut
                  · ipureintro; exact ⟨hRungEnv, hErrNN, hErrNU⟩
                  icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
                  · have hRejWith : McpInboundClassification.Intent.RejectsWith rejModel 400 (-32602) := by
                      dsimp only [rejection.ensures] at hRejEns
                      rw [hRejEns, hErrCode]; exact ⟨_, _, _, _, true, rfl⟩
                    wp_pures; imodintro; iapply Hpost; ileft
                    iexists request₀, rejVal, rejModel
                    isplitr; · ipureintro; rfl
                    isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
                    · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                      simp only [hPV, optionVal]; iframe
                    isplitl [HbodyUnk]
                    · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
                      ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
                    isplitl [HrejOwn]
                    · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
                    ipureintro
                    unfold classifyRequestBody.ensures
                    refine ⟨rfl,
                      fun hInit _ => False.elim (hNotLegInit
                        ⟨by rw [hGetMeth] at hInit; cases hInit; rfl,
                         fun c hC => hNoValidFromNotHas c (by simpa [hParamsEqUtf16] using hC)⟩),
                      fun _ claimed hClaim => False.elim (hNoValidFromNotHas claimed (by simpa [hParamsEqUtf16] using hClaim)),
                      fun _ hHas => False.elim (hNotHas (by simpa [hParamsEqUtf16] using hHas)),
                      fun _ _ _ => hRejWith,
                      fun _ _ me' _ _ hME' hKey' _ _ => False.elim (hNotHas ⟨me', by simpa [hParamsEqUtf16] using hME', by rw [hKey']; rfl⟩)⟩
                  · exact False.elim hRejThrows
                · exact False.elim hFalse
              · exact False.elim hFalse
            · exact False.elim hMetaThrows
        | false =>
          wp_pures; (try wp_if_false); wp_pures
          wp_apply InboundClassificationOutcome.legacy.wp_alloc $$ [] with %legLoc ⟨HidLeg, HkindLeg, HreasonLeg, HreqVerLeg⟩
          · itrivial
          wp_pures; wp_store; wp_store; wp_store; wp_pures
          have hValidNoClaim : InboundLegacyRouteReason.valid [0x6E, 0x6F, 0x2D, 0x63, 0x6C, 0x61, 0x69, 0x6D] := by
            unfold InboundLegacyRouteReason.valid; right; right; left; rfl
          cases hPV : request₀.protocolVersionHeader with
          | none =>
            simp only [optionVal]
            wp_pures; (try wp_if_false); wp_pures
            have hLeg := crb_legacy_toPerm (GF := GF) outPerm (l := legLoc) (reqVer := none) hValidNoClaim
            simp only [optionVal] at hLeg
            imod hLeg $$ HidLeg HkindLeg HreasonLeg HreqVerLeg with HoutOwn
            imodintro; iapply Hpost; ileft
            iexists request₀, il_val(#(.loc legLoc)), (.legacy [0x6E, 0x6F, 0x2D, 0x63, 0x6C, 0x61, 0x69, 0x6D] none)
            isplitr; · ipureintro; rfl
            isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
            · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
              simp only [hPV, optionVal]; iframe
            isplitl [HbodyUnk]
            · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
              ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
            isplitl [HoutOwn]; · iexact HoutOwn
            ipureintro
            unfold classifyRequestBody.ensures
            refine ⟨rfl,
              fun hInit _ => False.elim (hNotLegInit
                ⟨by rw [hGetMeth] at hInit; cases hInit; rfl,
                 fun c hC => hNoValidFromNotHas c (by simpa [hParamsEqUtf16] using hC)⟩),
              fun _ claimed hClaim => False.elim (hNoValidFromNotHas claimed (by simpa [hParamsEqUtf16] using hClaim)),
              fun _ hHas => False.elim (hNotHas (by simpa [hParamsEqUtf16] using hHas)),
              fun _ _ hMod => False.elim (by have := hHeaderModIff.2 hMod; cases this),
              fun _ _ me' _ _ hME' hKey' _ _ => False.elim (hNotHas ⟨me', by simpa [hParamsEqUtf16] using hME', by rw [hKey']; rfl⟩)⟩
          | some pvStr =>
            simp only [optionVal]
            wp_pures; (try wp_if_true); wp_pures; wp_store; wp_pures
            have hLeg := crb_legacy_toPerm (GF := GF) outPerm (l := legLoc) (reqVer := some pvStr) hValidNoClaim
            simp only [optionVal] at hLeg
            imod hLeg $$ HidLeg HkindLeg HreasonLeg HreqVerLeg with HoutOwn
            imodintro; iapply Hpost; ileft
            iexists request₀, il_val(#(.loc legLoc)), (.legacy [0x6E, 0x6F, 0x2D, 0x63, 0x6C, 0x61, 0x69, 0x6D] (some pvStr))
            isplitr; · ipureintro; rfl
            isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
            · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
              simp only [hPV, optionVal]; iframe
            isplitl [HbodyUnk]
            · iunfold src.types.types.JSONRPCRequest.own; isplit; · iexact HbodyUnk
              ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc, hId⟩
            isplitl [HoutOwn]; · iexact HoutOwn
            ipureintro
            unfold classifyRequestBody.ensures
            refine ⟨rfl,
              fun hInit _ => False.elim (hNotLegInit
                ⟨by rw [hGetMeth] at hInit; cases hInit; rfl,
                 fun c hC => hNoValidFromNotHas c (by simpa [hParamsEqUtf16] using hC)⟩),
              fun _ claimed hClaim => False.elim (hNoValidFromNotHas claimed (by simpa [hParamsEqUtf16] using hClaim)),
              fun _ hHas => False.elim (hNotHas (by simpa [hParamsEqUtf16] using hHas)),
              fun _ _ hMod => False.elim (by have := hHeaderModIff.2 hMod; cases this),
              fun _ _ me' _ _ hME' hKey' _ _ => False.elim (hNotHas ⟨me', by simpa [hParamsEqUtf16] using hME', by rw [hKey']; rfl⟩)⟩
    · exact False.elim hHasThrows

theorem classifyRequestBody.wp_proof
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF))
    (_wp_carriesValidModernEnvelopeClaim : carriesValidModernEnvelopeClaim.spec (GF := GF))
    (_wp_crossCheckMismatch : crossCheckMismatch.spec (GF := GF))
    (wp_isPlainObject : isPlainObject.spec (GF := GF))
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (wp_requestMetaOf : src.shared.envelope.requestMetaOf.spec (GF := GF))
    (_wp_validateEnvelopeMeta : src.shared.envelope.validateEnvelopeMeta.spec (GF := GF))
    (_wp_rejection : rejection.spec (GF := GF))
    (_h_new : src.types.errors.ProtocolError.new.spec (GF := GF))
    (wp_envelopeClaimVersion : src.shared.envelope.envelopeClaimVersion.spec (GF := GF))
    (wp_classificationForClaim : classificationForClaim.spec (GF := GF))
    (_wp_PROTOCOL_VERSION_META_KEY : core.constants.PROTOCOL_VERSION_META_KEY.spec (GF := GF)) :
    classifyRequestBody.spec (GF := GF) :=
  classifyRequestBody.wp_core wp_isModernProtocolVersion wp_isPlainObject
    wp_hasEnvelopeClaim wp_requestMetaOf wp_envelopeClaimVersion wp_classificationForClaim

end

end McpInboundClassification.src.shared.inboundClassification
