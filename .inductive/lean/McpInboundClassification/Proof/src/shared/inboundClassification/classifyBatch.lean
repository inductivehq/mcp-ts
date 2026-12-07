import McpInboundClassification.TypeLemmas
import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.src.shared.inboundClassification.classifyBatch
import McpInboundClassification.Spec.src.shared.inboundClassification.isPlainObject
import McpInboundClassification.Proof.src.shared.envelope.isPlainObject
import McpInboundClassification.Spec.src.shared.envelope.hasEnvelopeClaim
import McpInboundClassification.Spec.src.shared.inboundClassification.rejection
import McpInboundClassification.Proof.src.shared.inboundClassification.rejection
import McpInboundClassification.Spec.src.types.errors.ProtocolError.new
import McpInboundClassification.Spec.src.types.guards.isJSONRPCRequest
import McpInboundClassification.Spec.src.types.guards.isJSONRPCNotification
import McpInboundClassification.Spec.src.types.guards.isJSONRPCResultResponse
import McpInboundClassification.Spec.src.types.guards.isJSONRPCErrorResponse

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in
private theorem legacy_batch_toPerm (p : Perm) {l : Loc} :
    objId (GF := GF) .exclusive l -∗
    (l .ₗ "kind") ↦ some il_val(utf16("legacy")) -∗
    (l .ₗ "reason") ↦ some il_val(#(.str16 [0x62, 0x61, 0x74, 0x63, 0x68])) -∗
    (l .ₗ "requestedVersion") ↦ some il_val(undefined) -∗
    |==> InboundClassificationOutcome.own (GF := GF) p il_val(#(.loc l)) (.legacy [0x62, 0x61, 0x74, 0x63, 0x68] none) := by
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
  isplitr
  · ipureintro; unfold InboundLegacyRouteReason.valid; simp
  · simp only [optionVal]; iexact H3

theorem classifyBatch.wp_raw
    (boundary : McpInboundClassification.Intent.InboundBoundary)
    (hContract : McpInboundClassification.Intent.InboundContract (GF := GF) boundary)
    (wp_isPlainObject : isPlainObject.spec (GF := GF))
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (inPerm outPerm : Perm)
    (body : Loc) (body₀ : List Unknown) :
    {{ arrayAt (GF := GF) body inPerm.dfrac unknownAt body₀ ∗
       ⌜classifyBatch.requires ⟨body₀⟩⌝ }}
      il(&classifyBatch #(.loc body))
    {{ (res₁ : Val), RET res₁;
       ((∃ (ret₁ : Val) (retM₁ : InboundClassificationOutcome.Model), ⌜res₁ = il_val(injl(&ret₁))⌝ ∗
        arrayAt (GF := GF) body inPerm.dfrac unknownAt body₀ ∗ InboundClassificationOutcome.own (GF := GF) outPerm ret₁ retM₁ ∗
        ⌜classifyBatch.ensures ⟨⟨body₀⟩, retM₁⟩⌝) ∨
       (∃ (thrown : Val), ⌜res₁ = il_val(injr(&thrown))⌝ ∗
        arrayAt (GF := GF) body inPerm.dfrac unknownAt body₀ ∗
        ⌜classifyBatch.throws ⟨⟨body₀⟩, thrown⟩⌝)) }} := by
  have ⟨_, hReqGuard, _, hNotifGuard, _, hResGuard, hErrGuard, _, hProtoNew, _, _, _, _, _, _, _⟩ := hContract
  iintro %post ⟨Harr, %hNoForeign⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_checkReference_loc $$ [] with -; · itrivial
  wp_pures
  wp_apply wp_arrayLength $$ [Harr] with Harr
  · iexact Harr
  wp_pures
  by_cases hLen0 : (body₀.length : Int) = 0
  · rw [show decide ((body₀.length : Int) = 0) = true by simp [hLen0]]
    wp_pures
    wp_apply (hProtoNew (-32600) [0x42, 0x61, 0x64, 0x20, 0x52, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x3A, 0x20, 0x65, 0x6D, 0x70, 0x74, 0x79, 0x20, 0x4A, 0x53, 0x4F, 0x4E, 0x2D, 0x52, 0x50, 0x43, 0x20, 0x62, 0x61, 0x74, 0x63, 0x68] il_val(undefined) .undefined)
        $$ [] with %errVal ⟨-, %hErrCode, -, -, %hErrNotNull, %hErrNotUndef⟩
    · isplit
      · iunfold unknownAt; ipureintro; rfl
      · ipureintro; trivial
    wp_pures
    have hRungValid : InboundValidationRung.valid [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65] := by
      unfold InboundValidationRung.valid; simp
    wp_apply (rejection.wp_core boundary hContract outPerm
      [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65]
      [0x65, 0x6D, 0x70, 0x74, 0x79, 0x2D, 0x62, 0x61, 0x74, 0x63, 0x68]
      400 errVal true) $$ [] with %rejOut HrejOut
    · ipureintro; exact ⟨hRungValid, hErrNotNull, hErrNotUndef⟩
    icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
    · wp_pures; imodintro; iapply Hpost; ileft
      iexists rejVal, rejModel
      isplitr; · ipureintro; rfl
      isplitl [Harr]; · iexact Harr
      iunfold InboundLadderRejection.own at HrejOwn
      icases HrejOwn with ⟨HoutOwn, -⟩
      isplitl [HoutOwn]; · iexact HoutOwn
      ipureintro; dsimp only [rejection.ensures] at hRejEns; rw [hRejEns, hErrCode]
      right; exact ⟨_, _, _, _, true, rfl⟩
    · exact False.elim hRejThrows
  · rw [decide_eq_false hLen0]
    wp_pures
    let returnPost : Val → IProp GF := fun ret =>
      iprop(∃ rejVal rejModel, ⌜ret = il_val(injl(&rejVal))⌝ ∗
        InboundClassificationOutcome.own (GF := GF) outPerm rejVal rejModel ∗
        ⌜∃ rung cell message data settled, rejModel = .reject rung cell 400 (-32600) message data settled⌝)
    wp_apply (wp_arrayForOf (location := body) (fraction := inPerm.dfrac) (P := unknownAt) (ms := body₀)
      (invariant := fun _ => iprop(True)) (breakPost := iprop(False)) (returnPost := returnPost))
        $$ Harr with %loopOut ⟨Harr, HloopRes⟩
    · intro processed elem remaining elemVal hSplit
      iintro %cbPost ⟨-, #Helem⟩ HcbPost
      wp_pures
      have hElemMem : elem ∈ body₀ := by rw [hSplit]; simp
      have hElemNF : McpInboundClassification.Intent.UnknownNoForeign elem :=
        src.shared.envelope.UnknownNoForeign.list_mem hNoForeign hElemMem
      have hElemNotF := src.shared.envelope.UnknownNoForeign.not_foreign hElemNF
      wp_apply (wp_isPlainObject elemVal elem) $$ [] with %isObj ⟨-, %hIsObj⟩
      · isplit
        · iexact Helem
        · ipureintro; exact hElemNotF
      wp_pures
      wp_bind (if _ then _ else _)
      iapply (wp_wand (Φ := fun paramsOut =>
        iprop(∃ (paramsVal : Val) (paramsModel : Unknown), ⌜paramsOut = il_val(injl(&paramsVal))⌝ ∗
          unknownAt (GF := GF) paramsVal paramsModel ∗
          ⌜McpInboundClassification.Intent.UnknownNoForeign paramsModel⌝)))
      · cases isObj with
        | false =>
          wp_pures; imodintro
          iexists il_val(undefined), .undefined
          isplitr; · ipureintro; rfl
          isplitr
          · iunfold unknownAt; ipureintro; rfl
          · ipureintro; trivial
        | true =>
          obtain ⟨elemEntries, rfl⟩ := hIsObj.1 rfl
          ihave #HelemCopy := Helem
          iunfold unknownAt at HelemCopy
          icases HelemCopy with ⟨%elemLoc, %elemVals, ⟨%rfl, -⟩, -, -⟩
          wp_pures
          wp_apply wp_checkReference_loc $$ [] with -; · itrivial
          wp_pures
          have hParamsNotProto : ([0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] : List UInt16) ∉ objectPrototypeKeys := by decide
          wp_apply (wp_unknownGet (v := il_val(#(.loc elemLoc))) (es := elemEntries) (k := [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73]) (Or.inr hParamsNotProto))
              $$ [] with %pVal ⟨-, #HpAt⟩
          · iexact Helem
          wp_pures; imodintro
          iexists pVal, ((Unknown.object elemEntries).get (utf16 "params"))
          isplitr; · ipureintro; rfl
          isplitr
          · rw [show utf16 "params" = [0x70, 0x61, 0x72, 0x61, 0x6D, 0x73] by decide]; iexact HpAt
          · ipureintro; exact src.shared.envelope.UnknownNoForeign.get hElemNF (utf16 "params")
      iintro %paramsOut ⟨%paramsVal, %paramsModel, %rfl, #Hparams, %hParamsNF⟩
      wp_pures
      wp_apply (wp_hasEnvelopeClaim paramsVal paramsModel) $$ [] with %hasOut HhasOut
      · isplit
        · iexact Hparams
        · ipureintro; exact hParamsNF
      icases HhasOut with (⟨%hasClaim, %rfl, -, %hHasEns⟩ | ⟨%thrown, %rfl, -, %hHasThrows⟩)
      · cases hasClaim with
        | true =>
          wp_pures
          wp_apply (hProtoNew (-32600) [0x42, 0x61, 0x64, 0x20, 0x52, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x3A, 0x20, 0x4A, 0x53, 0x4F, 0x4E, 0x2D, 0x52, 0x50, 0x43, 0x20, 0x62, 0x61, 0x74, 0x63, 0x68, 0x65, 0x73, 0x20, 0x6D, 0x61, 0x79, 0x20, 0x6E, 0x6F, 0x74, 0x20, 0x63, 0x6F, 0x6E, 0x74, 0x61, 0x69, 0x6E, 0x20, 0x72, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x73, 0x20, 0x66, 0x6F, 0x72, 0x20, 0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C, 0x20, 0x72, 0x65, 0x76, 0x69, 0x73, 0x69, 0x6F, 0x6E, 0x20, 0x32, 0x30, 0x32, 0x36, 0x2D, 0x30, 0x37, 0x2D, 0x32, 0x38, 0x20, 0x6F, 0x72, 0x20, 0x6C, 0x61, 0x74, 0x65, 0x72] il_val(undefined) .undefined)
              $$ [] with %errVal ⟨-, %hErrCode, -, -, %hErrNotNull, %hErrNotUndef⟩
          · isplit
            · iunfold unknownAt; ipureintro; rfl
            · ipureintro; trivial
          wp_pures
          have hRungValid : InboundValidationRung.valid [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65] := by
            unfold InboundValidationRung.valid; simp
          wp_apply (rejection.wp_core boundary hContract outPerm
            [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65]
            [0x62, 0x61, 0x74, 0x63, 0x68, 0x2D, 0x77, 0x69, 0x74, 0x68, 0x2D, 0x6D, 0x6F, 0x64, 0x65, 0x72, 0x6E, 0x2D, 0x65, 0x6C, 0x65, 0x6D, 0x65, 0x6E, 0x74]
            400 errVal true) $$ [] with %rejOut HrejOut
          · ipureintro; exact ⟨hRungValid, hErrNotNull, hErrNotUndef⟩
          icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
          · wp_pures; imodintro; iapply HcbPost
            iapply wp_forOf_post_return
            iunfold returnPost
            iexists rejVal, rejModel
            isplitr; · ipureintro; rfl
            iunfold InboundLadderRejection.own at HrejOwn
            icases HrejOwn with ⟨HoutOwn, -⟩
            isplitl [HoutOwn]; · iexact HoutOwn
            ipureintro; dsimp only [rejection.ensures] at hRejEns; rw [hRejEns, hErrCode]
            exact ⟨_, _, _, _, true, rfl⟩
          · exact False.elim hRejThrows
        | false =>
          wp_pures
          wp_bind (if _ then _ else _)
          iapply (wp_wand (Φ := fun validVal => iprop(∃ valid : Bool, ⌜validVal = il_val(#(.bool valid))⌝)))
          · wp_apply (hReqGuard elemVal elem) $$ [] with %isReq ⟨-, -⟩
            · isplitl []
              · iexact Helem
              · isplit
                · ipureintro; exact hElemNotF
                · ipureintro; trivial
            cases isReq
            · (try wp_if_false); wp_pures
              wp_apply (hNotifGuard elemVal elem) $$ [] with %isNotif ⟨-, -⟩
              · isplitl []
                · iexact Helem
                · isplit
                  · ipureintro; exact hElemNotF
                  · ipureintro; trivial
              cases isNotif
              · (try wp_if_false); wp_pures
                wp_apply (hResGuard elemVal elem) $$ [] with %isRes ⟨-, -⟩
                · isplitl []
                  · iexact Helem
                  · isplit
                    · ipureintro; exact hElemNotF
                    · ipureintro; trivial
                cases isRes
                · (try wp_if_false); wp_pures
                  wp_apply (hErrGuard elemVal elem) $$ [] with %isErr ⟨-, -⟩
                  · isplitl []
                    · iexact Helem
                    · isplit
                      · ipureintro; exact hElemNotF
                      · ipureintro; trivial
                  iexists isErr; ipureintro; rfl
                · wp_if_true; imodintro; iexists true; ipureintro; rfl
              · wp_if_true; wp_if_true; imodintro; iexists true; ipureintro; rfl
            · wp_if_true; wp_if_true; wp_if_true; imodintro; iexists true; ipureintro; rfl
          iintro %validVal ⟨%valid, %rfl⟩
          wp_pures
          cases valid with
          | true =>
            wp_pures; (try wp_if_false); wp_pures
            imodintro; iapply HcbPost
            iapply wp_forOf_post_do
            itrivial
          | false =>
            wp_pures; (try wp_if_true); wp_pures
            wp_apply (hProtoNew (-32600) [0x42, 0x61, 0x64, 0x20, 0x52, 0x65, 0x71, 0x75, 0x65, 0x73, 0x74, 0x3A, 0x20, 0x4A, 0x53, 0x4F, 0x4E, 0x2D, 0x52, 0x50, 0x43, 0x20, 0x62, 0x61, 0x74, 0x63, 0x68, 0x20, 0x63, 0x6F, 0x6E, 0x74, 0x61, 0x69, 0x6E, 0x73, 0x20, 0x61, 0x6E, 0x20, 0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x6D, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65] il_val(undefined) .undefined)
                $$ [] with %errVal ⟨-, %hErrCode, -, -, %hErrNotNull, %hErrNotUndef⟩
            · isplit
              · iunfold unknownAt; ipureintro; rfl
              · ipureintro; trivial
            wp_pures
            have hRungValid : InboundValidationRung.valid [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65] := by
              unfold InboundValidationRung.valid; simp
            wp_apply (rejection.wp_core boundary hContract outPerm
              [0x6A, 0x73, 0x6F, 0x6E, 0x72, 0x70, 0x63, 0x2D, 0x73, 0x68, 0x61, 0x70, 0x65]
              [0x62, 0x61, 0x74, 0x63, 0x68, 0x2D, 0x77, 0x69, 0x74, 0x68, 0x2D, 0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x2D, 0x65, 0x6C, 0x65, 0x6D, 0x65, 0x6E, 0x74]
              400 errVal true) $$ [] with %rejOut HrejOut
            · ipureintro; exact ⟨hRungValid, hErrNotNull, hErrNotUndef⟩
            icases HrejOut with (⟨%rejVal, %rejModel, %rfl, HrejOwn, %hRejEns⟩ | ⟨%thrown, %rfl, %hRejThrows⟩)
            · wp_pures; imodintro; iapply HcbPost
              iapply wp_forOf_post_return
              iunfold returnPost
              iexists rejVal, rejModel
              isplitr; · ipureintro; rfl
              iunfold InboundLadderRejection.own at HrejOwn
              icases HrejOwn with ⟨HoutOwn, -⟩
              isplitl [HoutOwn]; · iexact HoutOwn
              ipureintro; dsimp only [rejection.ensures] at hRejEns; rw [hRejEns, hErrCode]
              exact ⟨_, _, _, _, true, rfl⟩
            · exact False.elim hRejThrows
      · exact False.elim hHasThrows
    · itrivial
    -- After loop
    icases HloopRes with (⟨%rfl, (- | Hfalse)⟩ | ⟨%retVal, %rfl, HretPost⟩)
    · wp_pures
      wp_apply InboundClassificationOutcome.legacy.wp_alloc $$ [] with %legLoc ⟨Hid, Hkind, Hreason, HreqVer⟩
      · itrivial
      wp_pures; wp_store; wp_store; wp_store; wp_pures
      imod (legacy_batch_toPerm outPerm) $$ Hid Hkind Hreason HreqVer with HoutOwn
      imodintro; iapply Hpost; ileft
      iexists il_val(#(.loc legLoc)), (.legacy [0x62, 0x61, 0x74, 0x63, 0x68] none)
      isplitr; · ipureintro; rfl
      isplitl [Harr]; · iexact Harr
      isplitl [HoutOwn]; · iexact HoutOwn
      ipureintro; exact Or.inl rfl
    · iexfalso; iexact Hfalse
    · iunfold returnPost at HretPost
      icases HretPost with ⟨%rejVal, %rejModel, %rfl, HoutOwn, %hRejShape⟩
      wp_pures; imodintro; iapply Hpost; ileft
      iexists rejVal, rejModel
      isplitr; · ipureintro; rfl
      isplitl [Harr]; · iexact Harr
      isplitl [HoutOwn]; · iexact HoutOwn
      ipureintro; exact Or.inr hRejShape

theorem classifyBatch.wp_proof
    (_wp_rejection : rejection.spec (GF := GF))
    (_h_new : src.types.errors.ProtocolError.new.spec (GF := GF))
    (wp_isPlainObject : isPlainObject.spec (GF := GF))
    (wp_hasEnvelopeClaim : src.shared.envelope.hasEnvelopeClaim.spec (GF := GF))
    (_h_req : src.types.guards.isJSONRPCRequest.spec (GF := GF))
    (_h_notif : src.types.guards.isJSONRPCNotification.spec (GF := GF))
    (_h_res : src.types.guards.isJSONRPCResultResponse.spec (GF := GF))
    (_h_err : src.types.guards.isJSONRPCErrorResponse.spec (GF := GF)) :
    classifyBatch.spec (GF := GF) := by
  intro boundary hContract p body body₀
  exact classifyBatch.wp_raw boundary hContract wp_isPlainObject wp_hasEnvelopeClaim p p body body₀

end

end McpInboundClassification.src.shared.inboundClassification
