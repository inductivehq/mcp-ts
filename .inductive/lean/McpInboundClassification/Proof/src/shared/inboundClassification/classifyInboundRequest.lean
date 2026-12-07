import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.classifyInboundRequest
import McpInboundClassification.Spec.src.shared.inboundClassification.stripHttpOws
import McpInboundClassification.Proof.src.shared.inboundClassification.stripHttpOws
import McpInboundClassification.Triple.String.Triples.Defs
import McpInboundClassification.Spec.String.toUpperCase
import McpInboundClassification.Spec.src.shared.inboundClassification.classifyBatch
import McpInboundClassification.Proof.src.shared.inboundClassification.classifyBatch
import McpInboundClassification.Triple.src.types.guards.Triples.Defs
import McpInboundClassification.Spec.src.types.guards.isJSONRPCResultResponse
import McpInboundClassification.Spec.src.types.guards.isJSONRPCErrorResponse
import McpInboundClassification.Spec.src.shared.inboundClassification.isPlainObject
import McpInboundClassification.Spec.src.types.guards.isJSONRPCRequest
import McpInboundClassification.Spec.src.shared.inboundClassification.classifyRequestBody
import McpInboundClassification.Spec.src.types.guards.isJSONRPCNotification
import McpInboundClassification.Spec.src.shared.inboundClassification.classifyNotificationBody
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Proof.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject
import McpInboundClassification.Proof.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Proof.src.shared.envelope.requestMetaOf
import McpInboundClassification.Proof.core.constants.PROTOCOL_VERSION_META_KEY

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option maxHeartbeats 1600000

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

private theorem unknownList_to_bigSepL2 :
    ∀ (vs : List Val) (ms : List Unknown),
      unknownList (GF := GF) vs ms ⊢
        [∗list] v;m ∈ vs;ms, unknownAt (GF := GF) v m
  | [], [] => by
    iintro _
    simp only [bigSepL2]
    itrivial
  | [], _ :: _ => by
    iintro H
    iunfold unknownList at H
    icases H with %hFalse
    exact False.elim hFalse
  | _ :: _, [] => by
    iintro H
    iunfold unknownList at H
    icases H with %hFalse
    exact False.elim hFalse
  | v :: vs, m :: ms => by
    iintro H
    iunfold unknownList at H
    icases H with ⟨Hv, Hvs⟩
    simp only [bigSepL2]
    isplitl [Hv]
    · iexact Hv
    · iapply unknownList_to_bigSepL2
      iexact Hvs

private theorem unknownAt_array_to_arrayAt (v : Val) (elements : List Unknown) :
    unknownAt (GF := GF) v (.array elements) ⊢
      ∃ arrLoc : Loc, ⌜v = il_val(#(.loc arrLoc))⌝ ∗
        arrayAt (GF := GF) arrLoc Perm.frozen.dfrac unknownAt elements := by
  iintro #H
  iunfold unknownAt at H
  icases H with ⟨%arrLoc, %arrVals, %rfl, #Hcell, #Hlist⟩
  ihave #Hbig := (unknownList_to_bigSepL2 (GF := GF) arrVals elements) $$ Hlist
  iexists arrLoc
  isplitr; · ipureintro; rfl
  iunfold arrayAt
  simp only [Perm.dfrac_frozen]
  iexists arrVals
  isplitr; · iexact Hcell
  iexact Hbig

private def HeaderOwsAligned (rawOpt trimmedOpt : Option (List UInt16)) : Prop :=
  (rawOpt = none ∧ trimmedOpt = none) ∨
  ∃ raw trimmed, rawOpt = some raw ∧ trimmedOpt = some trimmed ∧
    McpInboundClassification.Intent.OwsTrimmed raw trimmed

private theorem HeaderOwsAligned.eq_none {rawOpt trimmedOpt : Option (List UInt16)}
    (h : HeaderOwsAligned rawOpt trimmedOpt) : rawOpt = none → trimmedOpt = none := by
  intro hNone
  rcases h with ⟨_, hT⟩ | ⟨_, _, hSome, _, _⟩
  · exact hT
  · rw [hNone] at hSome; cases hSome

private theorem HeaderOwsAligned.headerTrimmed_iff {rawOpt trimmedOpt : Option (List UInt16)}
    (h : HeaderOwsAligned rawOpt trimmedOpt) (t : List UInt16) :
    McpInboundClassification.Intent.HeaderTrimmed rawOpt t ↔ trimmedOpt = some t := by
  constructor
  · intro ⟨raw, hRaw, hOws⟩
    rcases h with ⟨hNone, _⟩ | ⟨r, tr, hR, hT, hOws'⟩
    · rw [hNone] at hRaw; cases hRaw
    · rw [hRaw] at hR; cases hR
      have hEq := OwsTrimmed.unique hOws hOws'
      subst hEq
      exact hT
  · intro hT
    rcases h with ⟨_, hNone⟩ | ⟨r, tr, hR, hTr, hOws⟩
    · rw [hNone] at hT; cases hT
    · rw [hTr] at hT; cases hT
      exact ⟨r, hR, hOws⟩

private theorem HeaderOwsAligned.disagrees_iff {rawOpt trimmedOpt : Option (List UInt16)}
    (h : HeaderOwsAligned rawOpt trimmedOpt) (expected : List UInt16) :
    McpInboundClassification.Intent.HeaderDisagrees rawOpt expected ↔
      ∃ v, trimmedOpt = some v ∧ v ≠ expected := by
  constructor
  · intro ⟨t, hHT, hNe⟩
    exact ⟨t, (h.headerTrimmed_iff t).1 hHT, hNe⟩
  · intro ⟨v, hv, hNe⟩
    exact ⟨v, (h.headerTrimmed_iff v).2 hv, hNe⟩

private theorem HeaderOwsAligned.namesModern_iff {rawOpt trimmedOpt : Option (List UInt16)}
    (h : HeaderOwsAligned rawOpt trimmedOpt) :
    (∃ t, McpInboundClassification.Intent.HeaderTrimmed rawOpt t ∧
      McpInboundClassification.Intent.IsModernProtocolVersion t) ↔
      (∃ v, trimmedOpt = some v ∧ McpInboundClassification.Intent.IsModernProtocolVersion v) := by
  constructor
  · intro ⟨t, hHT, hMod⟩
    exact ⟨t, (h.headerTrimmed_iff t).1 hHT, hMod⟩
  · intro ⟨v, hv, hMod⟩
    exact ⟨v, (h.headerTrimmed_iff v).2 hv, hMod⟩

private theorem cir_post_not_post
    {boundary : McpInboundClassification.Intent.InboundBoundary}
    {request : InboundHttpRequest.Model} {outcome : InboundClassificationOutcome.Model}
    (hNotPost : boundary.stringCase.toUpperCase request.httpMethod ≠ utf16 "POST")
    (hEq : outcome = .legacy [0x68, 0x74, 0x74, 0x70, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] none) :
    classifyInboundRequest.ensures boundary ⟨⟨request⟩, request, outcome⟩ := by
  have hHttpStr : ([0x68, 0x74, 0x74, 0x70, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] : List UInt16) = utf16 "http-method" := by
    decide
  rw [hHttpStr] at hEq
  subst hEq
  refine ⟨⟨fun _ => rfl, fun hP => False.elim (hNotPost hP.1), fun hP => False.elim (hNotPost hP.1)⟩,
    ⟨fun hP => False.elim (hNotPost hP.1),
     fun hPN => False.elim (hNotPost hPN.1),
     fun hP => False.elim (hNotPost hP.1),
     fun _ _ _ hP => False.elim (hNotPost hP.1),
     fun _ _ hPN => False.elim (hNotPost hPN.1),
     fun _ hPN => False.elim (hNotPost hPN.1)⟩⟩

private theorem cir_not_request_not_notif_ensures
    {boundary : McpInboundClassification.Intent.InboundBoundary}
    {request : InboundHttpRequest.Model} {outcome : InboundClassificationOutcome.Model}
    (hUpperPost : boundary.stringCase.toUpperCase request.httpMethod = utf16 "POST")
    (hNoPost : ¬ McpInboundClassification.Intent.PostedRequest boundary request)
    (hNoNotif : ¬ McpInboundClassification.Intent.PostedNotification boundary request) :
    McpInboundClassification.Intent.nonPostAndEnvelopePrecedence boundary request outcome ∧
    McpInboundClassification.Intent.envelopeAndHeaderRejections boundary request outcome := by
  refine ⟨⟨fun hNe => False.elim (hNe hUpperPost),
    fun hP => False.elim (hNoPost hP),
    fun hP => False.elim (hNoPost hP)⟩,
    ⟨fun hP => False.elim (hNoPost hP),
     fun hPN => False.elim (hNoNotif hPN),
     fun hP => False.elim (hNoPost hP),
     fun _ _ _ hP => False.elim (hNoPost hP),
     fun _ _ hPN => False.elim (hNoNotif hPN),
     fun _ hPN => False.elim (hNoNotif hPN)⟩⟩

end

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyInboundRequest.wp_core
    (wp_stripHttpOws : stripHttpOws.spec (GF := GF))
    (wp_isPlainObject : isPlainObject.spec (GF := GF))
    (wp_classifyRequestBody : classifyRequestBody.spec (GF := GF))
    (wp_classifyNotificationBody : classifyNotificationBody.spec (GF := GF)) :
    classifyInboundRequest.spec (GF := GF) := by
  intro boundary hContract outPerm request request₀
  have ⟨hToUpper, hReqGuard, hReqShape, hNotifGuard, hNotifShape, hResGuard, hErrGuard, _,
    hProtoNew, _, _, _, _, _, _, _⟩ := hContract
  iintro %post ⟨HreqOwn, -⟩ Hpost
  iunfold InboundHttpRequest.own at HreqOwn
  icases HreqOwn with ⟨%reqLoc, %rfl, HidReq, HhttpMethod, HpvHdr, HmmHdr, HmnHdr, ⟨%wBody, HbodyField, #HbodyUnk, %hBodyNoForeign⟩⟩
  have hBodyNF : McpInboundClassification.Intent.UnknownNoForeign request₀.body :=
    src.shared.envelope.UnknownNoForeign.of_noForeign hBodyNoForeign
  have hBodyNotF : request₀.body.isForeign = false :=
    src.shared.envelope.UnknownNoForeign.not_foreign hBodyNF
  have hNfPure : ⊢ iprop(⌜request₀.body.noForeign = true⌝) := by ipureintro; exact hBodyNoForeign
  ihave #HnfPure := hNfPure
  wp_rec
  wp_pures
  wp_alloc reqRef with HreqRef
  wp_pures
  wp_apply InboundHttpRequest.wp_alloc $$ []
    with %o1Loc ⟨HidO1, Ho1Http, Ho1PV, Ho1MM, Ho1MN, Ho1Body⟩
  · itrivial
  wp_pures; wp_load; wp_pures
  wp_load; wp_store; wp_pures
  wp_load; wp_store; wp_pures
  wp_load; wp_store; wp_pures
  wp_load; wp_store; wp_pures
  wp_load; wp_store; wp_pures
  wp_load; wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures; wp_load; wp_pures
  -- Trim protocolVersionHeader
  wp_bind (if _ then _ else _)
  iapply (wp_wand (Φ := fun pvOut => iprop(
      (∃ pvTrim : Option (List UInt16), ⌜pvOut = il_val(injl(#()))⌝ ∗
        ⌜HeaderOwsAligned request₀.protocolVersionHeader pvTrim⌝ ∗
        (o1Loc .ₗ "protocolVersionHeader") ↦ some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) pvTrim)) ∗
      (reqLoc .ₗ "protocolVersionHeader") ↦{Perm.exclusive.dfrac}
        some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.protocolVersionHeader) ∗
      reqRef ↦ some il_val(#(.loc reqLoc))))) $$ [HpvHdr Ho1PV HreqRef]
  · cases hPV : request₀.protocolVersionHeader with
    | none =>
      (try simp only [optionVal])
      wp_pures; (try wp_if_false); (try wp_pures); (try imodintro)
      isplitl [Ho1PV]
      · iexists none; isplitr; · ipureintro; rfl
        isplitr; · ipureintro; exact Or.inl ⟨rfl, rfl⟩
        iexact Ho1PV
      · isplitl [HpvHdr]
        · iexact HpvHdr
        · iexact HreqRef
    | some pvRaw =>
      (try simp only [optionVal])
      wp_pures; (try wp_if_true); (try wp_pures)
      wp_load; wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      (try simp only [optionVal])
      wp_apply (wp_stripHttpOws pvRaw) $$ [] with %owsOut HowsOut
      · ipureintro; trivial
      icases HowsOut with (⟨%pvTrim, %rfl, %hPvOws⟩ | ⟨%thrown, %rfl, %hOwsThrows⟩)
      · wp_pures; wp_store; (try wp_pures); (try imodintro)
        isplitl [Ho1PV]
        · iexists (some pvTrim); isplitr; · ipureintro; rfl
          isplitr; · ipureintro; exact Or.inr ⟨pvRaw, pvTrim, rfl, rfl, hPvOws⟩
          iexact Ho1PV
        · isplitl [HpvHdr]
          · iexact HpvHdr
          · iexact HreqRef
      · exact False.elim hOwsThrows
  iintro %pvOut ⟨⟨%pvTrim, %rfl, %hPvAlign, Ho1PV⟩, HpvHdr, HreqRef⟩
  wp_pures
  wp_load; wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures; wp_load; wp_pures
  -- Trim mcpMethodHeader
  wp_bind (if _ then _ else _)
  iapply (wp_wand (Φ := fun mmOut => iprop(
      (∃ mmTrim : Option (List UInt16), ⌜mmOut = il_val(injl(#()))⌝ ∗
        ⌜HeaderOwsAligned request₀.mcpMethodHeader mmTrim⌝ ∗
        (o1Loc .ₗ "mcpMethodHeader") ↦ some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) mmTrim)) ∗
      (reqLoc .ₗ "mcpMethodHeader") ↦{Perm.exclusive.dfrac}
        some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.mcpMethodHeader) ∗
      reqRef ↦ some il_val(#(.loc reqLoc))))) $$ [HmmHdr Ho1MM HreqRef]
  · cases hMM : request₀.mcpMethodHeader with
    | none =>
      (try simp only [optionVal])
      wp_pures; (try wp_if_false); (try wp_pures); (try imodintro)
      isplitl [Ho1MM]
      · iexists none; isplitr; · ipureintro; rfl
        isplitr; · ipureintro; exact Or.inl ⟨rfl, rfl⟩
        iexact Ho1MM
      · isplitl [HmmHdr]
        · iexact HmmHdr
        · iexact HreqRef
    | some mmRaw =>
      (try simp only [optionVal])
      wp_pures; (try wp_if_true); (try wp_pures)
      wp_load; wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      (try simp only [optionVal])
      wp_apply (wp_stripHttpOws mmRaw) $$ [] with %owsOut HowsOut
      · ipureintro; trivial
      icases HowsOut with (⟨%mmTrim, %rfl, %hMmOws⟩ | ⟨%thrown, %rfl, %hOwsThrows⟩)
      · wp_pures; wp_store; (try wp_pures); (try imodintro)
        isplitl [Ho1MM]
        · iexists (some mmTrim); isplitr; · ipureintro; rfl
          isplitr; · ipureintro; exact Or.inr ⟨mmRaw, mmTrim, rfl, rfl, hMmOws⟩
          iexact Ho1MM
        · isplitl [HmmHdr]
          · iexact HmmHdr
          · iexact HreqRef
      · exact False.elim hOwsThrows
  iintro %mmOut ⟨⟨%mmTrim, %rfl, %hMmAlign, Ho1MM⟩, HmmHdr, HreqRef⟩
  wp_pures
  wp_load; wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures; wp_load; wp_pures
  -- Trim mcpNameHeader
  wp_bind (if _ then _ else _)
  iapply (wp_wand (Φ := fun mnOut => iprop(
      (∃ mnTrim : Option (List UInt16), ⌜mnOut = il_val(injl(#()))⌝ ∗
        ⌜HeaderOwsAligned request₀.mcpNameHeader mnTrim⌝ ∗
        (o1Loc .ₗ "mcpNameHeader") ↦ some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) mnTrim)) ∗
      (reqLoc .ₗ "mcpNameHeader") ↦{Perm.exclusive.dfrac}
        some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.mcpNameHeader) ∗
      reqRef ↦ some il_val(#(.loc reqLoc))))) $$ [HmnHdr Ho1MN HreqRef]
  · cases hMN : request₀.mcpNameHeader with
    | none =>
      (try simp only [optionVal])
      wp_pures; (try wp_if_false); (try wp_pures); (try imodintro)
      isplitl [Ho1MN]
      · iexists none; isplitr; · ipureintro; rfl
        isplitr; · ipureintro; exact Or.inl ⟨rfl, rfl⟩
        iexact Ho1MN
      · isplitl [HmnHdr]
        · iexact HmnHdr
        · iexact HreqRef
    | some mnRaw =>
      (try simp only [optionVal])
      wp_pures; (try wp_if_true); (try wp_pures)
      wp_load; wp_pures
      wp_apply wp_checkReference_loc $$ [] with -; · itrivial
      wp_pures; wp_load; wp_pures
      (try simp only [optionVal])
      wp_apply (wp_stripHttpOws mnRaw) $$ [] with %owsOut HowsOut
      · ipureintro; trivial
      icases HowsOut with (⟨%mnTrim, %rfl, %hMnOws⟩ | ⟨%thrown, %rfl, %hOwsThrows⟩)
      · wp_pures; wp_store; (try wp_pures); (try imodintro)
        isplitl [Ho1MN]
        · iexists (some mnTrim); isplitr; · ipureintro; rfl
          isplitr; · ipureintro; exact Or.inr ⟨mnRaw, mnTrim, rfl, rfl, hMnOws⟩
          iexact Ho1MN
        · isplitl [HmnHdr]
          · iexact HmnHdr
          · iexact HreqRef
      · exact False.elim hOwsThrows
  iintro %mnOut ⟨⟨%mnTrim, %rfl, %hMnAlign, Ho1MN⟩, HmnHdr, HreqRef⟩
  wp_pures
  wp_store; wp_pures
  let request₁ : InboundHttpRequest.Model :=
    ⟨request₀.httpMethod, pvTrim, mmTrim, mnTrim, request₀.body⟩
  -- Check HTTP method
  wp_load; wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures; wp_load; wp_pures
  wp_apply (wp_checkReference_value il_val(#(.str16 request₀.httpMethod)) _ (by simp) (by simp)) $$ [] with -; · itrivial
  wp_pures
  wp_apply (hToUpper request₀.httpMethod) $$ [] with %upperStr %hUpperEq
  · ipureintro; trivial
  wp_pures
  by_cases hIsPost : upperStr = [0x50, 0x4F, 0x53, 0x54]
  · have hUpperPost : boundary.stringCase.toUpperCase request₀.httpMethod = utf16 "POST" := by
      have hPostUtf16 : ([0x50, 0x4F, 0x53, 0x54] : List UInt16) = utf16 "POST" := by decide
      dsimp only at hUpperEq
      rw [← hUpperEq, hIsPost, hPostUtf16]
    rw [show (!decide (upperStr = [0x50, 0x4F, 0x53, 0x54])) = false by simp [hIsPost]]
    wp_pures; (try wp_if_false); (try wp_pures)
    -- Load body
    wp_load; wp_pures
    wp_apply wp_checkReference_loc $$ [] with -; · itrivial
    wp_pures; wp_load; wp_pures
    wp_apply (wp_unknownIsArray (m := request₀.body) hBodyNotF) $$ [] with ⟨-⟩
    · iexact HbodyUnk
    wp_pures
    cases hArr : request₀.body.isArray with
    | true =>
      (try wp_if_true); (try wp_pures)
      obtain ⟨elements, hBodyCase⟩ : ∃ elements, request₀.body = .array elements := by
        cases hB : request₀.body <;> simp_all [Unknown.isArray]
      have hArrEnt :
          unknownAt (GF := GF) wBody request₀.body ⊢
            unknownAt (GF := GF) wBody (.array elements) := by
        rw [← hBodyCase]
      ihave #HarrCopy := hArrEnt $$ HbodyUnk
      ihave #HarrEx := (unknownAt_array_to_arrayAt (GF := GF) wBody elements) $$ HarrCopy
      icases HarrEx with ⟨%arrLoc, %rfl, #HarrAt⟩
      have hArrNF : McpInboundClassification.Intent.UnknownNoForeign (.array elements) := by
        rw [← hBodyCase]; exact hBodyNF
      have hHasEnv : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF) :=
        src.shared.envelope.hasEnvelopeClaim.wp_proof
          (src.shared.envelope.requestMetaOf.wp_proof src.shared.envelope.isPlainObject.wp_proof)
          core.constants.PROTOCOL_VERSION_META_KEY.wp_proof
      wp_apply (classifyBatch.wp_raw boundary hContract wp_isPlainObject hHasEnv .frozen outPerm arrLoc elements)
        $$ [HarrAt] with %batchOut HbatchOut
      · isplit
        · iexact HarrAt
        · ipureintro; exact hArrNF
      icases HbatchOut with (⟨%retVal, %retModel, %rfl, -, HoutOwn, %hBatchEns⟩ | ⟨%thrown, %rfl, -, %hBatchThrows⟩)
      · wp_pures; imodintro; iapply Hpost; ileft
        iexists request₀, retVal, retModel
        isplitr; · ipureintro; rfl
        isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField]
        · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
          iframe
          isplit; · iexact HbodyUnk
          ipureintro; exact hBodyNoForeign
        isplitl [HoutOwn]; · iexact HoutOwn
        ipureintro
        have hNoPost : ¬ McpInboundClassification.Intent.PostedRequest boundary request₀ := by
          intro ⟨_, ⟨_, hObj⟩, _⟩; rw [hBodyCase] at hObj; cases hObj
        have hNoNotif : ¬ McpInboundClassification.Intent.PostedNotification boundary request₀ := by
          intro ⟨_, ⟨_, hObj⟩, _⟩; rw [hBodyCase] at hObj; cases hObj
        exact cir_not_request_not_notif_ensures hUpperPost hNoPost hNoNotif
      · exact False.elim hBatchThrows
    | false =>
      (try wp_if_false); (try wp_pures)
      -- Result or error response check
      wp_bind (if _ then #(.bool true) else _)
      iapply (wp_wand (Φ := fun reOut => iprop(∃ bResErr : Bool, ⌜reOut = il_val(#(.bool bResErr))⌝ ∗
          ⌜bResErr = true ↔ boundary.isResultResponse request₀.body ∨ boundary.isErrorResponse request₀.body⌝)))
      · wp_apply (hResGuard wBody request₀.body) $$ [] with %bRes ⟨-, %hbResIff⟩
        · isplit; · iexact HbodyUnk
          ipureintro; exact ⟨hBodyNotF, trivial⟩
        dsimp only at hbResIff
        wp_pures
        cases bRes with
        | true =>
          (try wp_if_true); (try wp_pures); (try imodintro)
          iexists true; isplitr; · ipureintro; rfl
          ipureintro; constructor <;> intro _
          · exact Or.inl (hbResIff.1 rfl)
          · rfl
        | false =>
          wp_pures
          wp_apply (hErrGuard wBody request₀.body) $$ [] with %bErr ⟨-, %hbErrIff⟩
          · isplit; · iexact HbodyUnk
            ipureintro; exact ⟨hBodyNotF, trivial⟩
          dsimp only at hbErrIff
          (try wp_pures); (try imodintro)
          iexists bErr; isplitr; · ipureintro; rfl
          ipureintro
          constructor
          · intro hT; exact Or.inr (hbErrIff.1 hT)
          · intro hOr
            rcases hOr with hR | hE
            · have hT := hbResIff.2 hR; cases hT
            · exact hbErrIff.2 hE
      iintro %reOut ⟨%bResErr, %rfl, %hbResErrIff⟩
      wp_pures
      cases bResErr with
      | true =>
        (try wp_if_true); (try wp_pures)
        have hResOrErr : boundary.isResultResponse request₀.body ∨ boundary.isErrorResponse request₀.body :=
          hbResErrIff.1 rfl
        wp_pures
        wp_apply InboundClassificationOutcome.legacy.wp_alloc $$ []
          with %legLoc ⟨HidL, HkindL, HreasonL, HreqVerL⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_store; (try wp_pures)
        have hLegValid : InboundLegacyRouteReason.valid [0x72, 0x65, 0x73, 0x70, 0x6F, 0x6E, 0x73, 0x65] := by
          unfold InboundLegacyRouteReason.valid; simp
        have hLegPure : ⊢ ⌜InboundLegacyRouteReason.valid [0x72, 0x65, 0x73, 0x70, 0x6F, 0x6E, 0x73, 0x65]⌝ := by
          ipureintro; exact hLegValid
        ihave HlegValid := hLegPure
        have hLegToPerm := InboundClassificationOutcome.legacy.toPermCells (GF := GF) outPerm (l := legLoc)
          (reason := [0x72, 0x65, 0x73, 0x70, 0x6F, 0x6E, 0x73, 0x65]) (requestedVersion := none)
        simp only [optionVal] at hLegToPerm
        imod hLegToPerm $$ HidL HkindL HreasonL HlegValid HreqVerL with HoutOwn
        imodintro; iapply Hpost; ileft
        iexists request₀, il_val(#(.loc legLoc)), (.legacy [0x72, 0x65, 0x73, 0x70, 0x6F, 0x6E, 0x73, 0x65] none)
        isplitr; · ipureintro; rfl
        isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField]
        · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
          iframe
          isplit; · iexact HbodyUnk
          ipureintro; exact hBodyNoForeign
        isplitl [HoutOwn]; · iexact HoutOwn
        ipureintro
        have hNoPost : ¬ McpInboundClassification.Intent.PostedRequest boundary request₀ := by
          intro ⟨_, _, _, hNR, hNE⟩
          rcases hResOrErr with hR | hE
          · exact hNR hR
          · exact hNE hE
        have hNoNotif : ¬ McpInboundClassification.Intent.PostedNotification boundary request₀ := by
          intro ⟨_, _, _, _, hNR, hNE⟩
          rcases hResOrErr with hR | hE
          · exact hNR hR
          · exact hNE hE
        exact cir_not_request_not_notif_ensures hUpperPost hNoPost hNoNotif
      | false =>
        (try wp_if_false); (try wp_pures)
        have hNotResp : ¬ boundary.isResultResponse request₀.body ∧ ¬ boundary.isErrorResponse request₀.body :=
          ⟨(fun hR => by have hT := hbResErrIff.2 (Or.inl hR); cases hT),
           (fun hE => by have hT := hbResErrIff.2 (Or.inr hE); cases hT)⟩
        wp_pures
        -- Plain object + JSONRPCRequest check
        wp_bind (if _ then _ else #(.bool false))
        iapply (wp_wand (Φ := fun reqChkOut => iprop(∃ bIsReq : Bool, ⌜reqChkOut = il_val(#(.bool bIsReq))⌝ ∗
            ⌜bIsReq = true ↔ (∃ entries, request₀.body = .object entries) ∧ boundary.isRequest request₀.body⌝)))
        · wp_apply (wp_isPlainObject wBody request₀.body) $$ [] with %bObj ⟨-, %hbObjIff⟩
          · isplit; · iexact HbodyUnk
            ipureintro; exact hBodyNotF
          wp_pures
          cases bObj with
          | false =>
            (try wp_if_false); (try wp_pures); (try imodintro)
            iexists false; isplitr; · ipureintro; rfl
            ipureintro; constructor
            · intro h; cases h
            · intro ⟨hEntries, _⟩
              have hT := hbObjIff.2 hEntries
              cases hT
          | true =>
            have hEntries := hbObjIff.1 rfl
            wp_pures
            wp_apply (hReqGuard wBody request₀.body) $$ [] with %bReq ⟨-, %hbReqIff⟩
            · isplit; · iexact HbodyUnk
              ipureintro; exact ⟨hBodyNotF, trivial⟩
            dsimp only at hbReqIff
            (try wp_pures); (try imodintro)
            iexists bReq; isplitr; · ipureintro; rfl
            ipureintro; constructor
            · intro hT; exact ⟨hEntries, hbReqIff.1 hT⟩
            · intro ⟨_, hR⟩; exact hbReqIff.2 hR
        iintro %reqChkOut ⟨%bIsReq, %rfl, %hbIsReqIff⟩
        wp_pures
        cases bIsReq with
        | true =>
          (try wp_if_true); (try wp_pures)
          obtain ⟨⟨bodyEntries, hBodyObj⟩, hIsReq⟩ := hbIsReqIff.1 rfl
          have hReqSh := hReqShape request₀.body hIsReq
          rw [hBodyObj] at hReqSh
          have hJsonReqEnt :
              unknownAt (GF := GF) wBody (.object bodyEntries) ⊢
                src.types.types.JSONRPCRequest.own (GF := GF) wBody (.object bodyEntries) := by
            iintro #H
            iunfold src.types.types.JSONRPCRequest.own
            isplit; · iexact H
            ipureintro
            rcases hReqSh with ⟨es, hEsEq, h1, h2, h3⟩
            exact ⟨es, hEsEq, h1, h2, h3, by rw [← hBodyObj]; exact hBodyNoForeign⟩
          have hObjEnt :
              unknownAt (GF := GF) wBody request₀.body ⊢
                unknownAt (GF := GF) wBody (.object bodyEntries) := by
            rw [← hBodyObj]
          ihave #HbodyObjUnk := hObjEnt $$ HbodyUnk
          ihave #HjsonReq := hJsonReqEnt $$ HbodyObjUnk
          imod (InboundHttpRequest.toPermCells .exclusive (l := o1Loc)
            (httpMethod := request₀.httpMethod)
            (protocolVersionHeader := pvTrim)
            (mcpMethodHeader := mmTrim)
            (mcpNameHeader := mnTrim)
            (body := request₀.body)
            (w₅ := wBody))
            $$ HidO1 Ho1Http Ho1PV Ho1MM Ho1MN Ho1Body HbodyUnk HnfPure with Ho1Own
          wp_pures
          wp_load; wp_pures
          wp_apply (wp_classifyRequestBody boundary hContract outPerm il_val(#(.loc o1Loc)) request₁ wBody (.object bodyEntries))
            $$ [Ho1Own] with %crbOut HcrbOut
          · isplitl [Ho1Own]
            · iexact Ho1Own
            · isplit; · iexact HjsonReq
              ipureintro; rw [← hBodyObj]; exact hBodyNF
          icases HcrbOut with (⟨%req1', %retVal, %retM, %rfl, -, -, HoutOwn, %hCrbEns⟩ | ⟨%req1', %thrown, %rfl, -, -, %hCrbThrows⟩)
          · wp_pures; imodintro; iapply Hpost; ileft
            iexists request₀, retVal, retM
            isplitr; · ipureintro; rfl
            isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField]
            · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
              iframe
              isplit; · iexact HbodyUnk
              ipureintro; exact hBodyNoForeign
            isplitl [HoutOwn]; · iexact HoutOwn
            ipureintro
            dsimp only [classifyRequestBody.ensures] at hCrbEns
            rcases hCrbEns with ⟨_, hInitNoMod, hInitMod, hEnvInvalid, hUnenvMod, hCrossCheck⟩
            rw [← hBodyObj] at hInitNoMod hInitMod hEnvInvalid hUnenvMod hCrossCheck
            have hNoNotif : ¬ McpInboundClassification.Intent.PostedNotification boundary request₀ :=
              fun ⟨_, _, hNotR, _⟩ => hNotR hIsReq
            refine ⟨⟨fun hNe => False.elim (hNe hUpperPost),
              fun _ hMeth hNoMod => ⟨fun hModHdr => (hInitNoMod hMeth hNoMod).1 ((hPvAlign.namesModern_iff).1 hModHdr),
                fun hNotModHdr => (hInitNoMod hMeth hNoMod).2 (mt (hPvAlign.namesModern_iff).2 hNotModHdr)⟩,
              fun _ hMeth claimed hValid => ⟨(hInitMod hMeth claimed hValid).1, fun hPvNone hMmNone => by
                simpa [hBodyObj] using (hInitMod hMeth claimed hValid).2 (hPvAlign.eq_none hPvNone) (hMmAlign.eq_none hMmNone)⟩⟩,
              ⟨fun _ hNotInit hHas me hME hIssues => hEnvInvalid hNotInit hHas me hME hIssues,
               fun hPN => False.elim (hNoNotif hPN),
               fun _ hNotInit hNoHas hModHdr => hUnenvMod hNotInit hNoHas ((hPvAlign.namesModern_iff).1 hModHdr),
               fun method claimed me _ hMeth hNotInit hME hLookup hIssues hDis => by
                 rcases hDis with hPVD | hMMD
                 · exact hCrossCheck method claimed me hMeth hNotInit hME hLookup hIssues (Or.inl ((hPvAlign.disagrees_iff claimed).1 hPVD))
                 · exact hCrossCheck method claimed me hMeth hNotInit hME hLookup hIssues (Or.inr ((hMmAlign.disagrees_iff method).1 hMMD)),
               fun _ _ hPN => False.elim (hNoNotif hPN),
               fun _ hPN => False.elim (hNoNotif hPN)⟩⟩
          · exact False.elim hCrbThrows
        | false =>
          (try wp_if_false); (try wp_pures)
          have hNoPost : ¬ McpInboundClassification.Intent.PostedRequest boundary request₀ := by
            intro ⟨_, hEntries, hReq, _⟩
            have hT := hbIsReqIff.2 ⟨hEntries, hReq⟩
            cases hT
          wp_pures
          -- Plain object + JSONRPCNotification check
          wp_bind (if _ then _ else #(.bool false))
          iapply (wp_wand (Φ := fun notifChkOut => iprop(∃ bIsNotif : Bool, ⌜notifChkOut = il_val(#(.bool bIsNotif))⌝ ∗
              ⌜bIsNotif = true ↔ (∃ entries, request₀.body = .object entries) ∧ boundary.isNotification request₀.body⌝)))
          · wp_apply (wp_isPlainObject wBody request₀.body) $$ [] with %bObj ⟨-, %hbObjIff⟩
            · isplit; · iexact HbodyUnk
              ipureintro; exact hBodyNotF
            wp_pures
            cases bObj with
            | false =>
              (try wp_if_false); (try wp_pures); (try imodintro)
              iexists false; isplitr; · ipureintro; rfl
              ipureintro; constructor
              · intro h; cases h
              · intro ⟨hEntries, _⟩
                have hT := hbObjIff.2 hEntries
                cases hT
            | true =>
              have hEntries := hbObjIff.1 rfl
              wp_pures
              wp_apply (hNotifGuard wBody request₀.body) $$ [] with %bNotif ⟨-, %hbNotifIff⟩
              · isplit; · iexact HbodyUnk
                ipureintro; exact ⟨hBodyNotF, trivial⟩
              dsimp only at hbNotifIff
              (try wp_pures); (try imodintro)
              iexists bNotif; isplitr; · ipureintro; rfl
              ipureintro; constructor
              · intro hT; exact ⟨hEntries, hbNotifIff.1 hT⟩
              · intro ⟨_, hN⟩; exact hbNotifIff.2 hN
          iintro %notifChkOut ⟨%bIsNotif, %rfl, %hbIsNotifIff⟩
          wp_pures
          cases bIsNotif with
          | true =>
            (try wp_if_true); (try wp_pures)
            obtain ⟨⟨bodyEntries, hBodyObj⟩, hIsNotif⟩ := hbIsNotifIff.1 rfl
            have hNotifSh := hNotifShape request₀.body hIsNotif
            rw [hBodyObj] at hNotifSh
            have hJsonNotifEnt :
                unknownAt (GF := GF) wBody (.object bodyEntries) ⊢
                  src.types.types.JSONRPCNotification.own (GF := GF) wBody (.object bodyEntries) := by
              iintro #H
              iunfold src.types.types.JSONRPCNotification.own
              isplit; · iexact H
              ipureintro
              rcases hNotifSh with ⟨es, hEsEq, h1, h2⟩
              exact ⟨es, hEsEq, h1, h2, by rw [← hBodyObj]; exact hBodyNoForeign⟩
            have hObjEnt :
                unknownAt (GF := GF) wBody request₀.body ⊢
                  unknownAt (GF := GF) wBody (.object bodyEntries) := by
              rw [← hBodyObj]
            ihave #HbodyObjUnk := hObjEnt $$ HbodyUnk
            ihave #HjsonNotif := hJsonNotifEnt $$ HbodyObjUnk
            imod (InboundHttpRequest.toPermCells .exclusive (l := o1Loc)
              (httpMethod := request₀.httpMethod)
              (protocolVersionHeader := pvTrim)
              (mcpMethodHeader := mmTrim)
              (mcpNameHeader := mnTrim)
              (body := request₀.body)
              (w₅ := wBody))
              $$ HidO1 Ho1Http Ho1PV Ho1MM Ho1MN Ho1Body HbodyUnk HnfPure with Ho1Own
            wp_pures
            wp_load; wp_pures
            wp_apply (wp_classifyNotificationBody boundary hContract outPerm il_val(#(.loc o1Loc)) request₁ wBody (.object bodyEntries))
              $$ [Ho1Own] with %cnbOut HcnbOut
            · isplitl [Ho1Own]
              · iexact Ho1Own
              · isplit; · iexact HjsonNotif
                ipureintro; rw [← hBodyObj]; exact hBodyNF
            icases HcnbOut with (⟨%req1', %retVal, %retM, %rfl, -, -, HoutOwn, %hCnbEns⟩ | ⟨%req1', %thrown, %rfl, -, -, %hCnbThrows⟩)
            · wp_pures; imodintro; iapply Hpost; ileft
              iexists request₀, retVal, retM
              isplitr; · ipureintro; rfl
              isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField]
              · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                iframe
                isplit; · iexact HbodyUnk
                ipureintro; exact hBodyNoForeign
              isplitl [HoutOwn]; · iexact HoutOwn
              ipureintro
              dsimp only [classifyNotificationBody.ensures] at hCnbEns
              rcases hCnbEns with ⟨_, hBadClaim, hClaimDis, hUnenvDis⟩
              rw [← hBodyObj] at hBadClaim hClaimDis hUnenvDis
              refine ⟨⟨fun hNe => False.elim (hNe hUpperPost),
                fun hP => False.elim (hNoPost hP),
                fun hP => False.elim (hNoPost hP)⟩,
                ⟨fun hP => False.elim (hNoPost hP),
                 fun _ hHas hNoClaim => hBadClaim hHas hNoClaim,
                 fun hP => False.elim (hNoPost hP),
                 fun _ _ _ hP => False.elim (hNoPost hP),
                 fun method claimed _ hMeth hClaim hDis => by
                   rcases hDis with hPVD | ⟨hMod, hMMD⟩
                   · exact hClaimDis method claimed hMeth hClaim (Or.inl ((hPvAlign.disagrees_iff claimed).1 hPVD))
                   · exact hClaimDis method claimed hMeth hClaim (Or.inr ⟨hMod, (hMmAlign.disagrees_iff method).1 hMMD⟩),
                 fun method _ hMeth hNoHas hModHdr hMmDis =>
                   hUnenvDis method hMeth hNoHas ((hPvAlign.namesModern_iff).1 hModHdr) ((hMmAlign.disagrees_iff method).1 hMmDis)⟩⟩
            · exact False.elim hCnbThrows
          | false =>
            (try wp_if_false); (try wp_pures)
            have hNoNotif : ¬ McpInboundClassification.Intent.PostedNotification boundary request₀ := by
              intro ⟨_, hEntries, _, hNotif, _⟩
              have hT := hbIsNotifIff.2 ⟨hEntries, hNotif⟩
              cases hT
            wp_pures
            wp_apply (hProtoNew (-32600)
              [0x42, 0x61, 0x64, 0x20, 0x52, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x3A, 0x20, 0x74, 0x68, 0x65, 0x20, 0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x20, 0x62, 0x6F, 0x64, 0x79, 0x20, 0x69, 0x73, 0x20, 0x6E, 0x6F, 0x74, 0x20, 0x61, 0x20, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x4A, 0x53, 0x4F, 0x4E, 0x2D, 0x52, 0x50, 0x43, 0x20, 0x6D, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65]
              il_val(undefined) .undefined)
                $$ [] with %errVal ⟨-, -, -, -, %hErrNotNull, %hErrNotUndef⟩
            · isplit
              · iunfold unknownAt; ipureintro; rfl
              · ipureintro; trivial
            wp_pures
            have hRungValid : InboundValidationRung.valid [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65] := by
              unfold InboundValidationRung.valid; simp
            wp_apply (rejection.wp_core boundary hContract outPerm
              [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65]
              [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x2D, 0x6A, 0x73, 0x6F, 0x6E, 0x2D, 0x72, 0x70, 0x63, 0x2D, 0x62, 0x6F, 0x64, 0x79]
              400 errVal true) $$ [] with %rejOut HrejOut
            · ipureintro; exact ⟨hRungValid, hErrNotNull, hErrNotUndef⟩
            icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
            · wp_pures; imodintro; iapply Hpost; ileft
              iexists request₀, rejVal, rejModel
              isplitr; · ipureintro; rfl
              isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField]
              · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                iframe
                isplit; · iexact HbodyUnk
                ipureintro; exact hBodyNoForeign
              iunfold InboundLadderRejection.own at HrejOwn
              icases HrejOwn with ⟨HoutOwn, -⟩
              isplitl [HoutOwn]; · iexact HoutOwn
              ipureintro
              exact cir_not_request_not_notif_ensures hUpperPost hNoPost hNoNotif
            · exact False.elim hRejThrows
  · have hNotPost : boundary.stringCase.toUpperCase request₀.httpMethod ≠ utf16 "POST" := by
      have hPostUtf16 : ([0x50, 0x4F, 0x53, 0x54] : List UInt16) = utf16 "POST" := by decide
      dsimp only at hUpperEq
      rw [← hUpperEq, ← hPostUtf16]
      exact hIsPost
    rw [show (!decide (upperStr = [0x50, 0x4F, 0x53, 0x54])) = true by simp [hIsPost]]
    wp_pures; (try wp_if_true); (try wp_pures)
    wp_apply InboundClassificationOutcome.legacy.wp_alloc $$ []
      with %legLoc ⟨HidL, HkindL, HreasonL, HreqVerL⟩
    · itrivial
    wp_pures; wp_store; wp_store; wp_store; (try wp_pures)
    have hLegValid : InboundLegacyRouteReason.valid [0x68, 0x74, 0x74, 0x70, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] := by
      unfold InboundLegacyRouteReason.valid; simp
    have hLegPure : ⊢ ⌜InboundLegacyRouteReason.valid [0x68, 0x74, 0x74, 0x70, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64]⌝ := by
      ipureintro; exact hLegValid
    ihave HlegValid := hLegPure
    have hLegToPerm := InboundClassificationOutcome.legacy.toPermCells (GF := GF) outPerm (l := legLoc)
      (reason := [0x68, 0x74, 0x74, 0x70, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64]) (requestedVersion := none)
    simp only [optionVal] at hLegToPerm
    imod hLegToPerm $$ HidL HkindL HreasonL HlegValid HreqVerL with HoutOwn
    imodintro; iapply Hpost; ileft
    iexists request₀, il_val(#(.loc legLoc)), (.legacy [0x68, 0x74, 0x74, 0x70, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] none)
    isplitr; · ipureintro; rfl
    isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField]
    · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
      iframe
      isplit; · iexact HbodyUnk
      ipureintro; exact hBodyNoForeign
    isplitl [HoutOwn]; · iexact HoutOwn
    ipureintro
    exact cir_post_not_post hNotPost rfl

theorem classifyInboundRequest.wp_proof (wp_stripHttpOws : stripHttpOws.spec (GF := GF))
    (_h_toUpperCase : String.toUpperCase.spec (GF := GF))
    (_wp_classifyBatch : classifyBatch.spec (GF := GF))
    (_h_isJSONRPCResultResponse : src.types.guards.isJSONRPCResultResponse.spec (GF := GF))
    (_h_isJSONRPCErrorResponse : src.types.guards.isJSONRPCErrorResponse.spec (GF := GF))
    (wp_isPlainObject : isPlainObject.spec (GF := GF))
    (_h_isJSONRPCRequest : src.types.guards.isJSONRPCRequest.spec (GF := GF))
    (wp_classifyRequestBody : classifyRequestBody.spec (GF := GF))
    (_h_isJSONRPCNotification : src.types.guards.isJSONRPCNotification.spec (GF := GF))
    (wp_classifyNotificationBody : classifyNotificationBody.spec (GF := GF))
    (_wp_rejection : rejection.spec (GF := GF))
    (_h_new : src.types.errors.ProtocolError.new.spec (GF := GF)) :
    classifyInboundRequest.spec (GF := GF) :=
  classifyInboundRequest.wp_core wp_stripHttpOws wp_isPlainObject wp_classifyRequestBody
    wp_classifyNotificationBody

end

end McpInboundClassification.src.shared.inboundClassification
