import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.classifyNotificationBody
import McpInboundClassification.Triple.src.shared.protocolEras.Triples.Defs
import McpInboundClassification.Spec.src.shared.protocolEras.isModernProtocolVersion
import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Spec.src.shared.envelope.envelopeClaimVersion
import McpInboundClassification.Spec.src.shared.envelope.requestMetaOf
import McpInboundClassification.Spec.src.shared.envelope.validateEnvelopeMeta
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject
import McpInboundClassification.Triple.core.constants.Triples.Defs
import McpInboundClassification.Spec.core.constants.PROTOCOL_VERSION_META_KEY
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Proof.src.shared.inboundClassification.rejection
import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Spec.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Proof.src.shared.inboundClassification.crossCheckMismatch
import McpInboundClassification.Spec.src.shared.inboundClassification.classificationForClaim

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option maxHeartbeats 1600000

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in
private theorem cnb_alloc_key_problem_wp :
    {{ True }} il(allocObj["key", "problem"])
    {{ l, RET il_val(#(.loc l));
       objId (GF := GF) .exclusive l ∗
       (l .ₗ "key") ↦ some il_val(#(.int 0)) ∗
       (l .ₗ "problem") ↦ some il_val(#(.int 0)) }} := by
  iintro %Φ _ HΦ
  iapply wp_allocObj _ (by decide)
  · itrivial
  iintro %l !> Hl
  iapply HΦ
  simp only [fieldCells, objId, Perm.dfrac_exclusive]
  icases Hl with ⟨H0, H1, H2, -⟩
  iframe

omit [Impls] in
private theorem cnb_alloc_env_wp :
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

private theorem cnb_crossCheck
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
  wp_apply hCC $$ []
  · ipureintro; exact ⟨(fun _ hx => by cases hx), trivial⟩
  iintro %res₁ Hres₁
  iapply HΦ
  icases Hres₁ with (⟨%ret₁, %retM₁, %hr, Hown, %hens⟩ | ⟨%thrown, %hr, %hthrows⟩)
  · ileft; iexists ret₁, retM₁
    isplitr; · ipureintro; exact hr
    isplitl [Hown]; · iexact Hown
    ipureintro; exact hens
  · exact False.elim hthrows

theorem classifyNotificationBody.wp_core
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF))
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (wp_envelopeClaimVersion : src.shared.envelope.envelopeClaimVersion.spec (GF := GF))
    (wp_requestMetaOf : src.shared.envelope.requestMetaOf.spec (GF := GF))
    (wp_validateEnvelopeMeta : src.shared.envelope.validateEnvelopeMeta.spec (GF := GF))
    (wp_PROTOCOL_VERSION_META_KEY : core.constants.PROTOCOL_VERSION_META_KEY.spec (GF := GF))
    (wp_classificationForClaim : classificationForClaim.spec (GF := GF)) :
    classifyNotificationBody.spec (GF := GF) := by
  intro boundary hContract outPerm request request₀ body body₀
  have ⟨_, _, _, _, _, _, _, _, hProtoNew, _, _, _, _, _, _, _⟩ := hContract
  iintro %post ⟨Hreq, HbodyOwn, %hBodyNF⟩ Hpost
  iunfold src.types.types.JSONRPCNotification.own at HbodyOwn
  icases HbodyOwn with ⟨#HbodyUnk, %hBodyShape⟩
  rcases hBodyShape with ⟨bodyEntries, hBodyEq, ⟨methVal, hMethLook, methStr, rfl⟩, hJsonRpc⟩
  subst hBodyEq
  ihave #HbodyCopy := HbodyUnk
  iunfold unknownAt at HbodyCopy
  icases HbodyCopy with ⟨%bodyLoc, %bodyVals, ⟨%rfl, %hBodyKeys⟩, -, -⟩
  iunfold InboundHttpRequest.own at Hreq
  icases Hreq with ⟨%reqLoc, %rfl, HidReq, HhttpMethod, HpvHdr, HmmHdr, HmnHdr, ⟨%wBody, HbodyField, HbodyFieldUnk⟩⟩
  have hParamsNotProto : ([0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] : List UInt16) ∉ objectPrototypeKeys := by decide
  have hMethNotProto : ([0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] : List UInt16) ∉ objectPrototypeKeys := by decide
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
  wp_apply (wp_hasEnvelopeClaim paramsVal paramsModel) $$ [] with %hasOut HhasOut
  · isplit
    · iexact HparamsAt
    · ipureintro; exact hParamsNF
  icases HhasOut with (⟨%hasClaim, %rfl, -, %hHasEns⟩ | ⟨%thrown, %rfl, -, %hHasThrows⟩)
  · cases hasClaim with
    | true =>
      have hHasClaim : McpInboundClassification.Intent.HasClaim paramsModel := hHasEns.1 rfl
      wp_pures; (try wp_if_true); wp_pures
      wp_apply (wp_envelopeClaimVersion paramsVal paramsModel) $$ [] with %cvOut HcvOut
      · isplit
        · iexact HparamsAt
        · ipureintro; exact hParamsNF
      icases HcvOut with (⟨%claimedOpt, %rfl, -, %hClaimEns⟩ | ⟨%thrown, %rfl, -, %hClaimThrows⟩)
      · cases claimedOpt with
        | none =>
          wp_pures; (try wp_if_true); wp_pures
          wp_apply (wp_requestMetaOf paramsVal paramsModel) $$ [] with %metaOut HmetaOut
          · isplit
            · iexact HparamsAt
            · ipureintro; exact hParamsNF
          icases HmetaOut with (⟨%metaVal, %metaOpt, %rfl, -, HmetaNullable, %hMetaEns⟩ | ⟨%thrown, %rfl, -, %hMetaThrows⟩)
          · rcases hMetaEns with ⟨metaEntries, rfl, hMetaEntriesOf⟩ | ⟨rfl, hNoME⟩
            · isimp only [nullable_some] at HmetaNullable
              ihave #HmetaCopy := HmetaNullable
              ihave #HmetaUnfold := HmetaCopy
              iunfold unknownAt at HmetaUnfold
              icases HmetaUnfold with ⟨%metaLoc, %metaVals, ⟨%rfl, -⟩, -, -⟩
              wp_pures; (try wp_if_false); wp_pures
              wp_apply (wp_validateEnvelopeMeta boundary hContract .frozen il_val(#(.loc metaLoc)) (.object metaEntries)) $$ [] with %issOut HissOut
              · isplit
                · iexact HmetaCopy
                · ipureintro; trivial
              icases HissOut with (⟨%issuesLoc, %issuesList, %rfl, -, #HissuesArr, %hIssuesEns⟩ | ⟨%thrown, %rfl, -, %hIssThrows⟩)
              · wp_pures
                wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                wp_pures
                let pred : src.wire.codec.EnvelopeIssue.Model → Bool := fun issue =>
                  decide (issue.key = [0x69, 0x6F, 0x2E, 0x6D, 0x6F, 0x64, 0x65, 0x6C, 0x63, 0x6F, 0x6E, 0x74, 0x65, 0x78, 0x74, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2F, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E])
                wp_apply (wp_arrayFindE (l := issuesLoc) (dq := Perm.frozen.dfrac)
                  (P := src.wire.codec.EnvelopeIssue.own .frozen) (ms := issuesList)
                  (g := pred) (E := fun _ => iprop(False)) iprop(True) ?_) $$ [HissuesArr] with %findOut HfindOut
                · intro issueVal issueModel _
                  iintro %fPost ⟨-, #Hissue⟩ HfPost
                  iunfold src.wire.codec.EnvelopeIssue.own at Hissue
                  icases Hissue with ⟨%iLoc, %rfl, -, HiKey, -⟩
                  wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures; wp_load; wp_pures
                  wp_apply wp_PROTOCOL_VERSION_META_KEY $$ [] with %keyStr ⟨%hKeyStr, -⟩
                  · ipureintro; trivial
                  subst hKeyStr
                  wp_pures; imodintro; iapply HfPost; ileft; ipureintro; rfl
                · isplitr; · itrivial
                  iexact HissuesArr
                icases HfindOut with ⟨_, (⟨%foundVal, %rfl, HfoundNullable⟩ | ⟨%thrown, %rfl, %hFalse⟩)⟩
                · wp_pures
                  wp_bind (if _ then _ else _)
                  iapply (wp_wand (Φ := fun ciVal => iprop(∃ (ciLoc : Loc) (ciKey ciProb : List UInt16),
                      ⌜ciVal = il_val(#(.loc ciLoc))⌝ ∗
                      (ciLoc .ₗ "key") ↦{Perm.frozen.dfrac} some il_val(#(.str16 ciKey)) ∗
                      (ciLoc .ₗ "problem") ↦{Perm.frozen.dfrac} some il_val(#(.str16 ciProb))))) $$ [HfoundNullable]
                  · cases hFound : issuesList.find? pred with
                    | none =>
                      isimp only [hFound, nullable_none] at HfoundNullable
                      icases HfoundNullable with %rfl
                      wp_pures; (try wp_if_true); wp_pures
                      wp_apply cnb_alloc_key_problem_wp $$ [] with %ciLoc ⟨HciId, HciKey, HciProb⟩
                      · itrivial
                      wp_pures
                      wp_apply wp_PROTOCOL_VERSION_META_KEY $$ [] with %keyStr ⟨%hKeyStr, -⟩
                      · ipureintro; trivial
                      wp_store; wp_store
                      imod cell_toPerm Perm.frozen $$ HciKey with HciKey
                      imod cell_toPerm Perm.frozen $$ HciProb with HciProb
                      imodintro
                      iexists ciLoc, keyStr, [0x65, 0x78, 0x70, 0x65, 0x63, 0x74, 0x65, 0x64, 0x20, 0x61, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x20, 0x73, 0x74, 0x72, 0x69, 0x6E, 0x67]
                      iframe
                      ipureintro; rfl
                    | some foundIssue =>
                      isimp only [hFound, nullable_some] at HfoundNullable
                      iunfold src.wire.codec.EnvelopeIssue.own at HfoundNullable
                      icases HfoundNullable with ⟨%ciLoc, %rfl, -, HciKey, HciProb⟩
                      wp_pures; (try wp_if_false); wp_pures; imodintro
                      iexists ciLoc, foundIssue.key, foundIssue.problem
                      iframe
                      ipureintro; rfl
                  iintro %ciVal ⟨%ciLoc, %ciKey, %ciProb, %rfl, HciKey, HciProb⟩
                  wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures; wp_load; wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures; wp_load; wp_pures
                  wp_apply cnb_alloc_env_wp $$ [] with %o₂ ⟨Ho₂Id, Ho₂Env⟩
                  · itrivial
                  wp_pures; wp_store; wp_pures
                  wp_apply (hProtoNew (-32602)
                    ([0x49, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x5F, 0x6D, 0x65, 0x74, 0x61, 0x20, 0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65, 0x20, 0x66, 0x6F, 0x72, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x72, 0x65, 0x76, 0x69, 0x73, 0x69, 0x6F, 0x6E, 0x20, 0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38, 0x3A, 0x20] ++ ciKey ++ [0x3A, 0x20] ++ ciProb)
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
                    [0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E, 0x2D, 0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65, 0x2D, 0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64]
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
                    · iunfold src.types.types.JSONRPCNotification.own; isplit; · iexact HbodyUnk
                      ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc⟩
                    isplitl [HrejOwn]
                    · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
                    ipureintro
                    dsimp only [rejection.ensures] at hRejEns
                    have hRejWith : McpInboundClassification.Intent.RejectsWith rejModel 400 (-32602) := by
                      rw [hRejEns, hErrCode]; exact ⟨_, _, _, _, true, rfl⟩
                    refine ⟨rfl, fun _ _ => hRejWith,
                      fun _ claimed _ hC _ => False.elim (by
                        have hEq := (hClaimEns claimed).2 (by simpa [hParamsEqUtf16] using hC)
                        cases hEq),
                      fun _ _ hNot => False.elim (hNot (by simpa [hParamsEqUtf16] using hHasClaim))⟩
                  · exact False.elim hRejThrows
                · exact False.elim hFalse
              · exact False.elim hIssThrows
            · exfalso
              rcases hHasClaim with ⟨me, hME, _⟩
              exact hNoME me hME
          · exact False.elim hMetaThrows
        | some claimed =>
          have hClaimedVer : McpInboundClassification.Intent.ClaimedVersion paramsModel claimed :=
            (hClaimEns claimed).1 rfl
          wp_pures; (try wp_if_false); wp_pures
          wp_bind (if _ then _ else _)
          iapply (wp_wand (Φ := fun pvOut => iprop(
              (∃ rejVal rejModel, ⌜pvOut = returnVal (il_val(injl(&rejVal)))⌝ ∗
                InboundLadderRejection.own (GF := GF) outPerm rejVal rejModel ∗
                ⌜McpInboundClassification.Intent.RejectsWith rejModel 400 (-32020)⌝ ∗
                ⌜∃ v, request₀.protocolVersionHeader = some v ∧ v ≠ claimed⌝) ∨
              (⌜pvOut = executeVal⌝ ∗ ⌜∀ v, request₀.protocolVersionHeader = some v → v = claimed⌝))))
          · cases hPV : request₀.protocolVersionHeader with
            | none =>
              simp only [optionVal]
              wp_pures; (try wp_if_false); wp_pures; imodintro
              iright; isplitr; · ipureintro; rfl
              ipureintro; intro _ hv; cases hv
            | some pvStr =>
              simp only [optionVal]
              wp_pures; (try wp_if_true); wp_pures
              by_cases hEqPV : pvStr = claimed
              · subst hEqPV
                rw [show decide (pvStr = pvStr) = true by simp]
                wp_pures; (try wp_if_false); wp_pures; imodintro
                iright; isplitr; · ipureintro; rfl
                ipureintro; intro v hv; cases hv; rfl
              · rw [show decide (pvStr = claimed) = false by simp [hEqPV]]
                wp_pures; (try wp_if_true); wp_pures
                wp_apply (cnb_crossCheck boundary hContract outPerm
                  [0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x62, 0x6F, 0x64, 0x79, 0x2D, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x2D, 0x6D, 0x69, 0x73, 0x6D, 0x61, 0x74, 0x63, 0x68]
                  pvStr
                  ([0x74, 0x68, 0x65, 0x20, 0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E, 0x20, 0x65, 0x6E, 0x76, 0x65, 0x6C, 0x6F, 0x70, 0x65, 0x20, 0x6E, 0x61, 0x6D, 0x65, 0x73, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x76, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x20] ++ claimed ++ [0x20, 0x62, 0x75, 0x74, 0x20, 0x74, 0x68, 0x65, 0x20, 0x4D, 0x43, 0x50, 0x2D, 0x50, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x2D, 0x56, 0x65, 0x72, 0x73, 0x69, 0x6F, 0x6E, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x20, 0x6E, 0x61, 0x6D, 0x65, 0x73, 0x20] ++ pvStr))
                    $$ [] with %ccOut HccOut
                · itrivial
                icases HccOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hFalse⟩)
                · wp_pures; imodintro; ileft
                  iexists rejVal, rejModel
                  isplitr; · ipureintro; rfl
                  isplitl [HrejOwn]; · iexact HrejOwn
                  ipureintro; exact ⟨hRejWith, pvStr, rfl, hEqPV⟩
                · exact False.elim hFalse
          iintro %pvOut (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith, %hPVDiff⟩ | ⟨%rfl, %hPVAgree⟩)
          · wp_pures; imodintro; iapply Hpost; ileft
            iexists request₀, rejVal, rejModel
            isplitr; · ipureintro; rfl
            isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
            · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
              iframe
            isplitl [HbodyUnk]
            · iunfold src.types.types.JSONRPCNotification.own; isplit; · iexact HbodyUnk
              ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc⟩
            isplitl [HrejOwn]
            · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
            ipureintro
            refine ⟨rfl,
              fun _ hNone => False.elim (hNone claimed (by simpa [hParamsEqUtf16] using hClaimedVer)),
              fun _ _ _ _ _ => hRejWith,
              fun _ _ hNot => False.elim (hNot (by simpa [hParamsEqUtf16] using hHasClaim))⟩
          · wp_pures
            have hClsCall := wp_classificationForClaim .frozen (some claimed)
            simp only [optionVal] at hClsCall
            wp_apply hClsCall $$ [] with %clsVal %clsModel ⟨#HclsOwn, %hClsEns⟩
            · ipureintro; trivial
            dsimp only [classificationForClaim.ensures] at hClsEns
            wp_pures
            ihave #HclsCopy := HclsOwn
            iunfold src.types.types.MessageClassification.own at HclsCopy
            icases HclsCopy with ⟨%clsLoc, %rfl, -, HclsEra, %hClsEraValid, -⟩
            wp_apply wp_checkReference_loc $$ [] with -; · itrivial
            wp_pures; wp_load; wp_pures
            wp_bind (if _ then _ else _)
            iapply (wp_wand (Φ := fun t49Out => iprop(
                (∃ t49 : Bool, ⌜t49Out = il_val(injl(#(.bool t49)))⌝ ∗
                  ⌜t49 = true ↔ McpInboundClassification.Intent.IsModernProtocolVersion claimed ∧ request₀.mcpMethodHeader ≠ none⌝) ∗
                (reqLoc .ₗ "mcpMethodHeader") ↦{Perm.exclusive.dfrac} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.mcpMethodHeader)))) $$ [HmmHdr]
            · by_cases hEraMod : clsModel.era = [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E]
              · have hIsMod : McpInboundClassification.Intent.IsModernProtocolVersion claimed :=
                  Classical.byContradiction fun hNotMod => by
                    have hLeg := (hClsEns.2 claimed rfl).2 hNotMod
                    rw [hLeg] at hEraMod; cases hEraMod
                rw [show decide (clsModel.era = [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E]) = true by simp [hEraMod]]
                wp_pures; (try wp_if_true); wp_pures
                wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                wp_pures; wp_load; wp_pures
                cases hMM : request₀.mcpMethodHeader with
                | none =>
                  simp only [optionVal]
                  imodintro
                  isplitr
                  · iexists false; isplitr; · ipureintro; simp
                    ipureintro; constructor <;> intro h <;> simp_all
                  · (try simp only [hMM, optionVal]); iexact HmmHdr
                | some mmStr =>
                  simp only [optionVal]
                  imodintro
                  isplitr
                  · iexists true; isplitr; · ipureintro; simp
                    ipureintro; constructor <;> intro _ <;> simp [hIsMod]
                  · (try simp only [hMM, optionVal]); iexact HmmHdr
              · have hNotMod : ¬ McpInboundClassification.Intent.IsModernProtocolVersion claimed := by
                  intro hMod
                  have hEq := (hClsEns.2 claimed rfl).1 hMod
                  rw [hEq] at hEraMod; exact hEraMod rfl
                rw [show decide (clsModel.era = [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E]) = false by simp [hEraMod]]
                wp_pures; imodintro
                isplitr
                · iexists false; isplitr; · ipureintro; rfl
                  ipureintro; constructor
                  · intro h; cases h
                  · intro ⟨hMod, _⟩; exact False.elim (hNotMod hMod)
                · iexact HmmHdr
            iintro %t49Out ⟨⟨%t49, %rfl, %ht49Iff⟩, HmmHdr⟩
            wp_pures
            wp_bind (if _ then _ else _)
            iapply (wp_wand (Φ := fun t54Out => iprop(
                (∃ t54 : Bool, ⌜t54Out = il_val(injl(#(.bool t54)))⌝ ∗
                  ⌜t54 = true ↔ McpInboundClassification.Intent.IsModernProtocolVersion claimed ∧ ∃ v, request₀.mcpMethodHeader = some v ∧ v ≠ methStr⌝) ∗
                (reqLoc .ₗ "mcpMethodHeader") ↦{Perm.exclusive.dfrac} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.mcpMethodHeader)))) $$ [HmmHdr]
            · cases t49 with
              | false =>
                have hNotBoth : ¬ (McpInboundClassification.Intent.IsModernProtocolVersion claimed ∧ request₀.mcpMethodHeader ≠ none) := by
                  intro h; have hT := ht49Iff.2 h; cases hT
                wp_pures; imodintro
                isplitr
                · iexists false; isplitr; · ipureintro; rfl
                  ipureintro; constructor
                  · intro h; cases h
                  · intro ⟨hMod, v, hv, _⟩; exact False.elim (hNotBoth ⟨hMod, by rw [hv]; simp⟩)
                · iexact HmmHdr
              | true =>
                obtain ⟨hIsMod, hMMNotNone⟩ := ht49Iff.1 rfl
                cases hMM : request₀.mcpMethodHeader with
                | none => exfalso; exact hMMNotNone hMM
                | some mmStr =>
                  wp_pures
                  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                  wp_pures; wp_load; wp_pures
                  simp only [optionVal]
                  by_cases hEqMM : mmStr = methStr
                  · subst hEqMM
                    rw [show decide (mmStr = mmStr) = true by simp]
                    imodintro
                    isplitr
                    · iexists false; isplitr; · ipureintro; rfl
                      ipureintro; constructor
                      · intro h; cases h
                      · intro ⟨_, v, hv, hNe⟩; cases hv; exact False.elim (hNe rfl)
                    · (try simp only [hMM, optionVal]); iexact HmmHdr
                  · rw [show decide (mmStr = methStr) = false by simp [hEqMM]]
                    imodintro
                    isplitr
                    · iexists true; isplitr; · ipureintro; rfl
                      ipureintro; constructor
                      · intro _; exact ⟨hIsMod, mmStr, rfl, hEqMM⟩
                      · intro _; rfl
                    · (try simp only [hMM, optionVal]); iexact HmmHdr
            iintro %t54Out ⟨⟨%t54, %rfl, %ht54Iff⟩, HmmHdr⟩
            wp_pures
            wp_bind (if _ then _ else _)
            iapply (wp_wand (Φ := fun mmOut => iprop(
                ((∃ rejVal rejModel, ⌜mmOut = returnVal (il_val(injl(&rejVal)))⌝ ∗
                  InboundLadderRejection.own (GF := GF) outPerm rejVal rejModel ∗
                  ⌜McpInboundClassification.Intent.RejectsWith rejModel 400 (-32020)⌝ ∗
                  ⌜McpInboundClassification.Intent.IsModernProtocolVersion claimed⌝ ∗
                  ⌜∃ v, request₀.mcpMethodHeader = some v ∧ v ≠ methStr⌝) ∨
                (⌜mmOut = executeVal⌝ ∗
                  ⌜McpInboundClassification.Intent.IsModernProtocolVersion claimed → ∀ v, request₀.mcpMethodHeader = some v → v = methStr⌝)) ∗
                (reqLoc .ₗ "mcpMethodHeader") ↦{Perm.exclusive.dfrac} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.mcpMethodHeader)))) $$ [HmmHdr]
            · cases t54 with
              | false =>
                have hMMAgree : McpInboundClassification.Intent.IsModernProtocolVersion claimed → ∀ v, request₀.mcpMethodHeader = some v → v = methStr := by
                  intro hMod v hv
                  exact Classical.byContradiction fun hNe => by
                    have hT := ht54Iff.2 ⟨hMod, v, hv, hNe⟩
                    cases hT
                wp_pures; imodintro
                isplitr
                · iright; isplitr; · ipureintro; rfl
                  ipureintro; exact hMMAgree
                · iexact HmmHdr
              | true =>
                obtain ⟨hIsMod, mmStr, hMM, hEqMM⟩ := ht54Iff.1 rfl
                wp_pures
                wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                wp_pures; wp_load; wp_pures
                wp_apply wp_checkReference_loc $$ [] with -; · itrivial
                wp_pures; wp_load; wp_pures
                (try simp only [hMM, optionVal]); wp_pures
                wp_apply (cnb_crossCheck boundary hContract outPerm
                  [0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x6D, 0x69, 0x73, 0x6D, 0x61, 0x74, 0x63, 0x68]
                  mmStr
                  ([0x74, 0x68, 0x65, 0x20, 0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E, 0x20, 0x62, 0x6F, 0x64, 0x79, 0x20, 0x6E, 0x61, 0x6D, 0x65, 0x73, 0x20, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x20] ++ methStr ++ [0x20, 0x62, 0x75, 0x74, 0x20, 0x74, 0x68, 0x65, 0x20, 0x4D, 0x63, 0x70, 0x2D, 0x4D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x20, 0x6E, 0x61, 0x6D, 0x65, 0x73, 0x20] ++ mmStr))
                    $$ [] with %ccOut HccOut
                · itrivial
                icases HccOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hFalse⟩)
                · wp_pures; imodintro; isplitl [HrejOwn]
                  · ileft; iexists rejVal, rejModel
                    isplitr; · ipureintro; rfl
                    isplitl [HrejOwn]; · iexact HrejOwn
                    ipureintro; exact ⟨hRejWith, hIsMod, mmStr, rfl, hEqMM⟩
                  · (try simp only [hMM, optionVal]); iexact HmmHdr
                · exact False.elim hFalse
            iintro %mmOut ⟨(⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith, -, -⟩ | ⟨%rfl, %hMMAgree⟩), HmmHdr⟩
            · wp_pures; imodintro; iapply Hpost; ileft
              iexists request₀, rejVal, rejModel
              isplitr; · ipureintro; rfl
              isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
              · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                iframe
              isplitl [HbodyUnk]
              · iunfold src.types.types.JSONRPCNotification.own; isplit; · iexact HbodyUnk
                ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc⟩
              isplitl [HrejOwn]
              · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
              ipureintro
              refine ⟨rfl,
                fun _ hNone => False.elim (hNone claimed (by simpa [hParamsEqUtf16] using hClaimedVer)),
                fun _ _ _ _ _ => hRejWith,
                fun _ _ hNot => False.elim (hNot (by simpa [hParamsEqUtf16] using hHasClaim))⟩
            · wp_pures
              wp_apply InboundClassificationOutcome.modern_notification.wp_alloc $$ []
                with %mnLoc ⟨HidMN, HkindMN, HmkMN, HmsgMN, HclsMN⟩
              · itrivial
              wp_pures; wp_store; wp_store; wp_store; wp_store; (try wp_pures)
              have hShape : ∃ entries, Unknown.object bodyEntries = .object entries ∧
                  (∃ val, entries.lookup [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] = some val ∧ ∃ s, val = .string s) ∧
                  (∃ val, entries.lookup [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63] = some val ∧ ∃ s, val = .string s ∧ s = [0x32, 0x2E, 0x30]) ∧
                  (Unknown.object bodyEntries).noForeign = true :=
                ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc.1, hJsonRpc.2⟩
              have hNotifOwnEntail :
                  unknownAt (GF := GF) il_val(#(.loc bodyLoc)) (.object bodyEntries) ⊢
                    src.types.types.JSONRPCNotification.own (GF := GF) il_val(#(.loc bodyLoc)) (.object bodyEntries) := by
                iintro #H
                iunfold src.types.types.JSONRPCNotification.own
                isplit; · iexact H
                ipureintro; exact hShape
              ihave #HnotifOwn := hNotifOwnEntail $$ HbodyUnk
              imod (InboundClassificationOutcome.modern_notification.toPermCells outPerm (l := mnLoc)
                (message := .object bodyEntries) (classification := clsModel)
                (w₃ := il_val(#(.loc bodyLoc))) (w₄ := il_val(#(.loc clsLoc))))
                $$ HidMN HkindMN HmkMN HmsgMN HnotifOwn HclsMN HclsOwn with HoutOwn
              imodintro; iapply Hpost; ileft
              iexists request₀, il_val(#(.loc mnLoc)), (.modern_notification (.object bodyEntries) clsModel)
              isplitr; · ipureintro; rfl
              isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
              · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
                iframe
              isplitr
              · iexact HnotifOwn
              isplitl [HoutOwn]; · iexact HoutOwn
              ipureintro
              refine ⟨rfl,
                fun _ hNone => False.elim (hNone claimed (by simpa [hParamsEqUtf16] using hClaimedVer)),
                fun method' claimed' hMethGet hC2 hDis => False.elim (by
                  have hEqM : method' = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
                  subst hEqM
                  have hEqC : claimed' = claimed := by
                    have h1 := (hClaimEns claimed').2 (by simpa [hParamsEqUtf16] using hC2)
                    dsimp only at h1; cases h1; rfl
                  subst hEqC
                  rcases hDis with ⟨v, hv, hNe⟩ | ⟨hMod, v, hv, hNe⟩
                  · exact hNe (hPVAgree v hv)
                  · exact hNe (hMMAgree hMod v hv)),
                fun _ _ hNot => False.elim (hNot (by simpa [hParamsEqUtf16] using hHasClaim))⟩
      · exact False.elim hClaimThrows
    | false =>
      have hNotHas : ¬ McpInboundClassification.Intent.HasClaim paramsModel := fun h => by
        have hT := hHasEns.2 h; cases hT
      wp_pures; (try wp_if_false); wp_pures
      cases headerNamesModern with
      | true =>
        have hModPV : ∃ v, request₀.protocolVersionHeader = some v ∧ McpInboundClassification.Intent.IsModernProtocolVersion v :=
          hHeaderModIff.1 rfl
        wp_pures; (try wp_if_true); wp_pures
        wp_apply wp_checkReference_loc $$ [] with -; · itrivial
        wp_pures; wp_load; wp_pures
        wp_bind (if _ then _ else _)
        iapply (wp_wand (Φ := fun t73Out => iprop(
            (∃ t73 : Bool, ⌜t73Out = il_val(injl(#(.bool t73)))⌝ ∗
              ⌜t73 = true ↔ ∃ v, request₀.mcpMethodHeader = some v ∧ v ≠ methStr⌝) ∗
            (reqLoc .ₗ "mcpMethodHeader") ↦{Perm.exclusive.dfrac} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.mcpMethodHeader)))) $$ [HmmHdr]
        · cases hMM : request₀.mcpMethodHeader with
          | none =>
            simp only [optionVal]
            wp_pures; (try wp_if_false); wp_pures; imodintro
            isplitr
            · iexists false; isplitr; · ipureintro; rfl
              ipureintro; simp
            · (try (try simp only [hMM, optionVal])); iexact HmmHdr
          | some mmStr =>
            simp only [optionVal]
            wp_pures; (try wp_if_true); wp_pures
            wp_apply wp_checkReference_loc $$ [] with -; · itrivial
            wp_pures; wp_load; wp_pures
            (try simp only [optionVal])
            by_cases hEqMM : mmStr = methStr
            · subst hEqMM
              rw [show decide (mmStr = mmStr) = true by simp]
              (try wp_pures); imodintro
              isplitr
              · iexists false; isplitr; · ipureintro; simp
                ipureintro; constructor
                · intro h; cases h
                · intro ⟨v, hv, hNe⟩; cases hv; exact False.elim (hNe rfl)
              · (try (try simp only [hMM, optionVal])); iexact HmmHdr
            · rw [show decide (mmStr = methStr) = false by simp [hEqMM]]
              (try wp_pures); imodintro
              isplitr
              · iexists true; isplitr; · ipureintro; simp
                ipureintro; constructor
                · intro _; exact ⟨mmStr, rfl, hEqMM⟩
                · intro _; rfl
              · (try (try simp only [hMM, optionVal])); iexact HmmHdr
        iintro %t73Out ⟨⟨%t73, %rfl, %ht73Iff⟩, HmmHdr⟩
        wp_pures
        wp_bind (if _ then _ else _)
        iapply (wp_wand (Φ := fun mmOut => iprop(
            ((∃ rejVal rejModel, ⌜mmOut = returnVal (il_val(injl(&rejVal)))⌝ ∗
              InboundLadderRejection.own (GF := GF) outPerm rejVal rejModel ∗
              ⌜McpInboundClassification.Intent.RejectsWith rejModel 400 (-32020)⌝ ∗
              ⌜∃ v, request₀.mcpMethodHeader = some v ∧ v ≠ methStr⌝) ∨
            (⌜mmOut = executeVal⌝ ∗ ⌜∀ v, request₀.mcpMethodHeader = some v → v = methStr⌝)) ∗
            (reqLoc .ₗ "mcpMethodHeader") ↦{Perm.exclusive.dfrac} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.mcpMethodHeader)))) $$ [HmmHdr]
        · cases t73 with
          | false =>
            have hMMAgree : ∀ v, request₀.mcpMethodHeader = some v → v = methStr := by
              intro v hv
              exact Classical.byContradiction fun hNe => by
                have hT := ht73Iff.2 ⟨v, hv, hNe⟩
                cases hT
            wp_pures; imodintro
            isplitr
            · iright; isplitr; · ipureintro; rfl
              ipureintro; exact hMMAgree
            · iexact HmmHdr
          | true =>
            obtain ⟨mmStr, hMM, hEqMM⟩ := ht73Iff.1 rfl
            wp_pures
            wp_apply wp_checkReference_loc $$ [] with -; · itrivial
            wp_pures; wp_load; wp_pures
            wp_apply wp_checkReference_loc $$ [] with -; · itrivial
            wp_pures; wp_load; wp_pures
            (try simp only [hMM, optionVal]); wp_pures
            wp_apply (cnb_crossCheck boundary hContract outPerm
              [0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E, 0x2D, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x2D, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x2D, 0x6D, 0x69, 0x73, 0x6D, 0x61, 0x74, 0x63, 0x68]
              mmStr
              ([0x74, 0x68, 0x65, 0x20, 0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E, 0x20, 0x62, 0x6F, 0x64, 0x79, 0x20, 0x6E, 0x61, 0x6D, 0x65, 0x73, 0x20, 0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x20] ++ methStr ++ [0x20, 0x62, 0x75, 0x74, 0x20, 0x74, 0x68, 0x65, 0x20, 0x4D, 0x63, 0x70, 0x2D, 0x4D, 0x65, 0x74, 0x68, 0x6F, 0x64, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x20, 0x6E, 0x61, 0x6D, 0x65, 0x73, 0x20] ++ mmStr))
                $$ [] with %ccOut HccOut
            · itrivial
            icases HccOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith⟩ | ⟨%thrown, %rfl, %hFalse⟩)
            · wp_pures; imodintro; isplitl [HrejOwn]
              · ileft; iexists rejVal, rejModel
                isplitr; · ipureintro; rfl
                isplitl [HrejOwn]; · iexact HrejOwn
                ipureintro; exact ⟨hRejWith, mmStr, rfl, hEqMM⟩
              · (try simp only [hMM, optionVal]); iexact HmmHdr
            · exact False.elim hFalse
        iintro %mmOut ⟨(⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejWith, -⟩ | ⟨%rfl, %hMMAgree⟩), HmmHdr⟩
        · wp_pures; imodintro; iapply Hpost; ileft
          iexists request₀, rejVal, rejModel
          isplitr; · ipureintro; rfl
          isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
          · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
            iframe
          isplitl [HbodyUnk]
          · iunfold src.types.types.JSONRPCNotification.own; isplit; · iexact HbodyUnk
            ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc⟩
          isplitl [HrejOwn]
          · iunfold InboundLadderRejection.own at HrejOwn; icases HrejOwn with ⟨HoutOwn, -⟩; iexact HoutOwn
          ipureintro
          refine ⟨rfl,
            fun hHas _ => False.elim (hNotHas (by simpa [hParamsEqUtf16] using hHas)),
            fun _ _ _ ⟨me, hME, hK⟩ _ => False.elim (hNotHas ⟨me, by simpa [hParamsEqUtf16] using hME, by rw [hK]; rfl⟩),
            fun _ _ _ _ _ => hRejWith⟩
        · wp_pures
          wp_apply InboundClassificationOutcome.modern_notification.wp_alloc $$ []
            with %mnLoc ⟨HidMN, HkindMN, HmkMN, HmsgMN, HclsMN⟩
          · itrivial
          wp_pures; wp_store; wp_store; wp_store; wp_pures
          wp_apply src.types.types.MessageClassification.wp_alloc $$ []
            with %clsLoc ⟨HidC, HeraC, HrevC⟩
          · itrivial
          wp_pures; wp_store; wp_store; (try wp_pures)
          have hEraPure : ⊢ ⌜([0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E] : List UInt16) = [0x6C, 0x65, 0x67, 0x61, 0x63, 0x79] ∨
              ([0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E] : List UInt16) = [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E]⌝ := by
            ipureintro; right; rfl
          ihave HeraValid := hEraPure
          imod (src.types.types.MessageClassification.toPermCells .frozen (l := clsLoc)
            (era := [0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E]) (revision := request₀.protocolVersionHeader))
            $$ HidC HeraC HeraValid HrevC with #HclsOwn
          wp_store; wp_pures
          have hShape : ∃ entries, Unknown.object bodyEntries = .object entries ∧
              (∃ val, entries.lookup [0x6D, 0x65, 0x74, 0x68, 0x6F, 0x64] = some val ∧ ∃ s, val = .string s) ∧
              (∃ val, entries.lookup [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63] = some val ∧ ∃ s, val = .string s ∧ s = [0x32, 0x2E, 0x30]) ∧
              (Unknown.object bodyEntries).noForeign = true :=
            ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc.1, hJsonRpc.2⟩
          have hNotifOwnEntail :
              unknownAt (GF := GF) il_val(#(.loc bodyLoc)) (.object bodyEntries) ⊢
                src.types.types.JSONRPCNotification.own (GF := GF) il_val(#(.loc bodyLoc)) (.object bodyEntries) := by
            iintro #H
            iunfold src.types.types.JSONRPCNotification.own
            isplit; · iexact H
            ipureintro; exact hShape
          ihave #HnotifOwn := hNotifOwnEntail $$ HbodyUnk
          imod (InboundClassificationOutcome.modern_notification.toPermCells outPerm (l := mnLoc)
            (message := .object bodyEntries)
            (classification := ⟨[0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E], request₀.protocolVersionHeader⟩)
            (w₃ := il_val(#(.loc bodyLoc))) (w₄ := il_val(#(.loc clsLoc))))
            $$ HidMN HkindMN HmkMN HmsgMN HnotifOwn HclsMN HclsOwn with HoutOwn
          imodintro; iapply Hpost; ileft
          iexists request₀, il_val(#(.loc mnLoc)),
            (.modern_notification (.object bodyEntries) ⟨[0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E], request₀.protocolVersionHeader⟩)
          isplitr; · ipureintro; rfl
          isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
          · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
            iframe
          isplitr
          · iexact HnotifOwn
          isplitl [HoutOwn]; · iexact HoutOwn
          ipureintro
          refine ⟨rfl,
            fun hHas _ => False.elim (hNotHas (by simpa [hParamsEqUtf16] using hHas)),
            fun _ _ _ ⟨me, hME, hK⟩ _ => False.elim (hNotHas ⟨me, by simpa [hParamsEqUtf16] using hME, by rw [hK]; rfl⟩),
            fun method' hMethGet _ _ hDis => False.elim (by
              have hEqM : method' = methStr := by rw [hGetMeth] at hMethGet; cases hMethGet; rfl
              subst hEqM
              rcases hDis with ⟨v, hv, hNe⟩
              exact hNe (hMMAgree v hv))⟩
      | false =>
        wp_pures; (try wp_if_false); wp_pures
        wp_apply InboundClassificationOutcome.legacy.wp_alloc $$ []
          with %legLoc ⟨HidL, HkindL, HreasonL, HreqVerL⟩
        · itrivial
        wp_pures; wp_store; wp_store; wp_store; wp_pures
        wp_bind (if _ then _ else _)
        iapply (wp_wand (Φ := fun _ => iprop((legLoc .ₗ "requestedVersion") ↦ some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) request₀.protocolVersionHeader)))) $$ [HreqVerL]
        · cases hPV : request₀.protocolVersionHeader with
          | none =>
            simp only [optionVal]
            wp_pures; (try wp_if_false); (try wp_pures); imodintro; iexact HreqVerL
          | some pvStr =>
            simp only [optionVal]
            wp_pures; (try wp_if_true); (try wp_pures); wp_store; (try wp_pures); imodintro; iexact HreqVerL
        iintro %_ HreqVerL
        wp_pures
        have hLegValid : InboundLegacyRouteReason.valid [0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E] := by
          unfold InboundLegacyRouteReason.valid; right; right; right; left; rfl
        have hLegPure : ⊢ ⌜InboundLegacyRouteReason.valid [0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E]⌝ := by
          ipureintro; exact hLegValid
        ihave HlegValid := hLegPure
        imod (InboundClassificationOutcome.legacy.toPermCells outPerm (l := legLoc)
          (reason := [0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E])
          (requestedVersion := request₀.protocolVersionHeader))
          $$ HidL HkindL HreasonL HlegValid HreqVerL with HoutOwn
        imodintro; iapply Hpost; ileft
        iexists request₀, il_val(#(.loc legLoc)),
          (.legacy [0x6E, 0x6F, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6F, 0x6E] request₀.protocolVersionHeader)
        isplitr; · ipureintro; rfl
        isplitl [HidReq HhttpMethod HpvHdr HmmHdr HmnHdr HbodyField HbodyFieldUnk]
        · iunfold InboundHttpRequest.own; iexists reqLoc; isplitr; · ipureintro; rfl
          iframe
        isplitl [HbodyUnk]
        · iunfold src.types.types.JSONRPCNotification.own; isplit; · iexact HbodyUnk
          ipureintro; exact ⟨bodyEntries, rfl, ⟨_, hMethLook, methStr, rfl⟩, hJsonRpc⟩
        isplitl [HoutOwn]; · iexact HoutOwn
        ipureintro
        refine ⟨rfl,
          fun hHas _ => False.elim (hNotHas (by simpa [hParamsEqUtf16] using hHas)),
          fun _ _ _ ⟨me, hME, hK⟩ _ => False.elim (hNotHas ⟨me, by simpa [hParamsEqUtf16] using hME, by rw [hK]; rfl⟩),
          fun _ _ _ hMod _ => False.elim (by have := hHeaderModIff.2 hMod; cases this)⟩
  · exact False.elim hHasThrows

theorem classifyNotificationBody.wp_proof
    (wp_isModernProtocolVersion : src.shared.protocolEras.isModernProtocolVersion.spec (GF := GF))
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (wp_envelopeClaimVersion : src.shared.envelope.envelopeClaimVersion.spec (GF := GF))
    (wp_requestMetaOf : src.shared.envelope.requestMetaOf.spec (GF := GF))
    (wp_validateEnvelopeMeta : src.shared.envelope.validateEnvelopeMeta.spec (GF := GF))
    (wp_PROTOCOL_VERSION_META_KEY : core.constants.PROTOCOL_VERSION_META_KEY.spec (GF := GF))
    (_wp_rejection : rejection.spec (GF := GF))
    (_h_new : src.types.errors.ProtocolError.new.spec (GF := GF))
    (_wp_crossCheckMismatch : crossCheckMismatch.spec (GF := GF))
    (wp_classificationForClaim : classificationForClaim.spec (GF := GF)) :
    classifyNotificationBody.spec (GF := GF) :=
  classifyNotificationBody.wp_core wp_isModernProtocolVersion wp_hasEnvelopeClaim wp_envelopeClaimVersion
    wp_requestMetaOf wp_validateEnvelopeMeta wp_PROTOCOL_VERSION_META_KEY wp_classificationForClaim

end

end McpInboundClassification.src.shared.inboundClassification
