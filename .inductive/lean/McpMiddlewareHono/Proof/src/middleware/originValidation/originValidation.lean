import McpMiddlewareHono.TypeLemmas
import McpMiddlewareHono.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareHono.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareHono.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareHono.Spec.server.server.middleware.originValidation.validateOriginHeader
import McpMiddlewareHono.Triple.HonoRequest.Triples.Defs
import McpMiddlewareHono.Spec.HonoRequest.header_2
import McpMiddlewareHono.Triple.Context.Triples.Defs
import McpMiddlewareHono.Spec.Context.req
import McpMiddlewareHono.Spec.Context.json_1
import InductiveLean.TypeScript.Unknown
import InductiveLean.TypeScript.Effect
import InductiveLean.TypeScript.Turn
import InductiveLean.TypeScript.Throw

namespace McpMiddlewareHono.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false
section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in
private theorem originHeaderPasses_of_validated_true {urlBoundary : Web.UrlBoundary}
    {allowedOriginHostnames : List (List UInt16)} {originHeader : Option (List UInt16)}
    {origin hostname : Option (List UInt16)}
    (hEnsures : server.server.middleware.originValidation.validateOriginHeader.ensures urlBoundary
      { old := { originHeader := originHeader.map some, allowedOriginHostnames := allowedOriginHostnames },
        ret := server.server.middleware.originValidation.OriginValidationResult.Model.true origin hostname }) :
    Intent.originHeaderPasses urlBoundary allowedOriginHostnames originHeader := by
  obtain ⟨-, hDenied, hRules⟩ := hEnsures
  rcases originHeader with _ | header
  · exact Or.inl rfl
  · by_cases hEmpty : header = []
    · subst hEmpty
      exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ?_)
      cases hParse : urlBoundary.parse header with
      | none =>
        obtain ⟨_, _, _, hContradiction⟩ := hDenied header rfl hEmpty (Or.inl hParse)
        cases hContradiction
      | some parsed =>
        by_cases hHostname : parsed.hostname = []
        · obtain ⟨_, _, _, hContradiction⟩ :=
            hDenied header rfl hEmpty (Or.inr ⟨parsed, hParse, hHostname⟩)
          cases hContradiction
        · by_cases hAllowlisted : Intent.originAllowlisted allowedOriginHostnames parsed
          · exact ⟨header, parsed, rfl, hParse, hHostname, hAllowlisted⟩
          · obtain ⟨_, _, _, hContradiction⟩ :=
              (hRules header rfl hEmpty).2 parsed hParse hHostname hAllowlisted
            cases hContradiction

omit [Impls] in
private theorem not_originHeaderPasses_of_validated_false {urlBoundary : Web.UrlBoundary}
    {allowedOriginHostnames : List (List UInt16)} {originHeader : Option (List UInt16)}
    {errorCode message : List UInt16} {originHeaderEcho hostname : Option (List UInt16)}
    (hEnsures : server.server.middleware.originValidation.validateOriginHeader.ensures urlBoundary
      { old := { originHeader := originHeader.map some, allowedOriginHostnames := allowedOriginHostnames },
        ret := server.server.middleware.originValidation.OriginValidationResult.Model.false errorCode message originHeaderEcho hostname }) :
    ¬ Intent.originHeaderPasses urlBoundary allowedOriginHostnames originHeader := by
  obtain ⟨hAbsent, -, hRules⟩ := hEnsures
  rintro (hNone | hEmpty | ⟨header, parsed, hHeader, hParse, hHostname, hAllowlisted⟩)
  · subst hNone
    obtain ⟨_, _, hContradiction⟩ := hAbsent (Or.inl rfl)
    cases hContradiction
  · subst hEmpty
    obtain ⟨_, _, hContradiction⟩ := hAbsent (Or.inr (Or.inr rfl))
    cases hContradiction
  · subst hHeader
    by_cases hEmpty : header = []
    · subst hEmpty
      obtain ⟨_, _, hContradiction⟩ := hAbsent (Or.inr (Or.inr rfl))
      cases hContradiction
    · obtain ⟨_, _, hContradiction⟩ :=
        (hRules header rfl hEmpty).1 parsed ⟨hParse, hHostname, hAllowlisted⟩
      cases hContradiction

omit [Impls] in
private theorem wp_throwOutT_throw_afterCall (turnName : TurnName) (turn task reason : Val)
    (shared afterCall : IProp GF) (post : Val → IProp GF) :
    isLock turnName turn shared -∗ locked turnName -∗ shared -∗
      owesTurn turnName shared afterCall task -∗ afterCall -∗
      WP il(&throwOutT &turn &task v(injr(&reason))) {{ post }} := by
  iintro #Hlock Hlocked Hshared Howes Hafter
  ihave HcanYield := canYield_intro turnName shared afterCall task $$ [Howes Hafter]
  · iframe Howes Hafter
  iapply (wp_throwOutT_throw turnName turn task reason shared) $$ Hlock Hlocked Hshared HcanYield

omit [Impls] in
private theorem wp_normalize_unit_ret (v : Val) (P : Val → IProp GF) :
    P (if v == il_val(#()) then il_val(undefined) else v) ⊢
      WP il(if &v = #() then undefined else &v) {{ r, P r }} := by
  by_cases hUnit : v = il_val(#())
  · subst hUnit
    simp only [beq_self_eq_true, ite_true]
    iintro HP
    wp_pures
    simp only [beq_self_eq_true]
    wp_pures
    (try wp_if_true)
    imodintro
    iexact HP
  · have hSafe : Val.compareSafe v il_val(#()) = true := by
      simp [Val.compareSafe, Val.isUnboxed, BaseLit.isUnboxed]
    have hNotUnit : (v == il_val(#())) = false := by simp [hUnit]
    simp only [hNotUnit, Bool.false_eq_true, ite_false]
    iintro HP
    wp_pures
    simp only [hNotUnit]
    wp_pures
    (try wp_if_false)
    imodintro
    iexact HP

theorem originValidation.wp_core
    (h_validateOriginHeader : server.server.middleware.originValidation.validateOriginHeader.spec (GF := GF))
    (h_json_1 : Context.json_1.spec (GF := GF)) :
    originValidation.spec (GF := GF) := by
  intro urlBoundary honoBoundary effOwn hUrlContract hHonoContract I γ turn allowedOriginHostnames allowedOriginHostnames₀
  obtain ⟨hReq, hHeader⟩ := hHonoContract
  iintro %post ⟨#Hlock, Hlocked, HI, Harr, -⟩ Hpost
  ihave #Harr := Harr
  wp_rec
  wp_pures
  imodintro
  ispecialize Hpost $$ %_ %(fun s₀ c nextRel s₁ outcome =>
    Intent.honoOriginMiddlewareRelation urlBoundary (honoBoundary.header c (utf16 "origin")) allowedOriginHostnames₀ s₀ c nextRel s₁ outcome)
  iapply Hpost
  iframe Hlocked HI
  isplitl [Harr]
  · iexact Harr
  isplitr
  · iapply (fnAtWET2_intro (frame := iprop(locked γ ∗ I)) (effOwn := effOwn)
      (firstArgumentOwn := valueElem fun m => m)
      (secondArgumentOwn := fnAtWET0 iprop(locked γ ∗ I) effOwn (fun (r : Val) (m : Unit → Prop) => pending γ I r (fun ρ => iprop(∃ α, voidElem ρ α ∗ ⌜m α⌝))))
      (resultOwn := fun (r : Val) (m : Option Val → Prop) => pending γ I r (fun ρ => iprop(∃ α, (valueElem fun m => optionVal il_val(undefined) (fun x => x) m) ρ α ∗ ⌜m α⌝)))
      iprop(isLock γ turn I ∗ arrayAt allowedOriginHostnames Perm.frozen.dfrac strElem allowedOriginHostnames₀))
    · intro s₀ c c₀ next nextRel
      iintro %callPost ⟨⟨#Hlock, #Harr⟩, ⟨Hlocked, HI⟩, Heff, %hc, #Hnext⟩ HcallPost
      subst hc
      wp_pures
      let afterCall : IProp GF :=
        iprop(∃ s₁, effOwn s₁ ∗
          ⌜Intent.honoOriginEffRel urlBoundary (honoBoundary.header c (utf16 "origin")) allowedOriginHostnames₀ s₀ c nextRel s₁⌝)
      let valuePost : Val → IProp GF :=
        fun ρ => iprop(∃ α, (valueElem fun m => optionVal il_val(undefined) (fun x => x) m) ρ α ∗
          ⌜Intent.honoOriginPromisePred urlBoundary (honoBoundary.header c (utf16 "origin")) allowedOriginHostnames₀ s₀ c nextRel α⌝)
      wp_apply (wp_asyncT_effect γ turn _ I effOwn s₀ afterCall valuePost) $$ Hlock Hlocked HI Heff
      · iintro %task Hlocked HI Heff Howes
        wp_pures
        by_cases hCNN : Intent.IsNonNullish c
        · wp_apply (wp_checkReference_value c _ hCNN.1 hCNN.2) $$ [] with -
          · itrivial
          wp_pures
          wp_apply (hReq c) $$ [] with %reqVal ⟨%hReqEq, %hReqNN⟩
          · ipureintro; trivial
          wp_pures
          wp_apply (wp_checkReference_value reqVal _ hReqNN.1 hReqNN.2) $$ [] with -
          · itrivial
          wp_pures
          wp_apply (hHeader reqVal [0x6F, 0x72, 0x69, 0x67, 0x69, 0x6E]) $$ [] with %hdrVal %hHdrEq
          · ipureintro; trivial
          wp_pures
          have hHdrMatch : hdrVal = honoBoundary.header c (utf16 "origin") := by
            dsimp only at hReqEq hHdrEq
            have hKey : ([0x6F, 0x72, 0x69, 0x67, 0x69, 0x6E] : List UInt16) = utf16 "origin" := by decide
            rw [hKey] at hHdrEq
            rw [hHdrEq, hReqEq]; rfl
          have hOpt : optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) hdrVal =
              optionVal il_val(undefined) (fun x => optionVal il_val(null) (fun x => il_val(#(.str16 x))) x) (hdrVal.map some) :=
            hdrVal.rec rfl (fun _ => rfl)
          rw [hOpt]
          have hVal := h_validateOriginHeader urlBoundary hUrlContract .frozen (hdrVal.map some) allowedOriginHostnames allowedOriginHostnames₀
          wp_apply hVal $$ [Harr] with %valRes HvalRes
          · isplitl [Harr]
            · iexact Harr
            · ipureintro; trivial
          icases HvalRes with (⟨%resVal, %resModel, %hRet, -, HresOwn, %hValEns⟩ | ⟨%thrown, %hThrow, -, %hValThrows⟩)
          · subst hRet
            wp_pures
            cases resModel with
            | true origin hostname =>
              have hPasses : Intent.originHeaderPasses urlBoundary allowedOriginHostnames₀ (honoBoundary.header c (utf16 "origin")) := by
                rw [← hHdrMatch]
                exact originHeaderPasses_of_validated_true hValEns
              iunfold server.server.middleware.originValidation.OriginValidationResult.own at HresOwn
              icases HresOwn with ⟨%resLoc, %hResLoc, -, Hok, -, -⟩
              subst hResLoc
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              wp_load
              wp_pures
              wp_apply (wp_fnAtWET0 (frame := iprop(locked γ ∗ I)) (effOwn := effOwn)) $$ [Hnext Hlocked HI Heff]
                with %nextOutcome ⟨⟨Hlocked, HI⟩, (⟨%eff₁, %pNext, %pNextM, %hNextPair, Heff₁, HpendingNext⟩ | ⟨%eff₁, %thrownNext, %hNextThrowPair, Heff₁⟩)⟩
              · iframe Hnext Hlocked HI Heff
              · obtain ⟨hNext, hNextRel⟩ := hNextPair
                subst hNext
                wp_pures
                ihave HcanYield := canYield_intro γ I afterCall task $$ [Howes Heff₁]
                · iframe Howes
                  iexists eff₁
                  iframe Heff₁
                  ipureintro
                  exact ⟨fun _ => ⟨fun _ => ⟨.inl pNextM, hNextRel⟩, fun hNo => absurd hPasses hNo⟩, fun hNo => absurd hCNN hNo⟩
                wp_apply (wp_awaitT γ turn task pNext I (fun ρ => iprop(∃ α, voidElem ρ α ∗ ⌜pNextM α⌝))) $$ [Hlocked HI HcanYield HpendingNext]
                  with %awaited ⟨Hlocked, HI, HcanYield, ⟨%unitVal, %hVoid, %hpNext⟩⟩
                · iframe Hlock Hlocked HI HcanYield HpendingNext
                cases unitVal
                wp_pures
                wp_bind (&throwOutT _ _ _)
                iapply wp_throwOutT_return
                wp_pures
                iapply (wp_normalize_unit_ret awaited (fun r => iprop(locked γ ∗ I ∗ canYield γ I task ∗ valuePost r)))
                iframe Hlocked HI HcanYield
                by_cases hAwaitedUnit : awaited = il_val(#())
                · simp only [hAwaitedUnit, beq_self_eq_true, ite_true]
                  iexists none
                  ipureintro
                  refine ⟨rfl, fun _ _ => ⟨eff₁, pNextM, hNextRel, hpNext⟩⟩
                · have hNotUnit : (awaited == il_val(#())) = false := by simp [hAwaitedUnit]
                  simp only [hNotUnit, Bool.false_eq_true, ite_false]
                  iexists (some awaited)
                  ipureintro
                  refine ⟨rfl, fun _ _ => ⟨eff₁, pNextM, hNextRel, hpNext⟩⟩
              · obtain ⟨hThrownNext, hNextRel⟩ := hNextThrowPair
                subst hThrownNext
                wp_pures
                wp_bind (&throwOutT _ _ _)
                iapply (wp_throwOutT_throw_afterCall γ turn task thrownNext I afterCall) $$ Hlock Hlocked HI Howes [Heff₁]
                iexists eff₁
                iframe Heff₁
                ipureintro
                exact ⟨fun _ => ⟨fun _ => ⟨.inr thrownNext, hNextRel⟩, fun hNo => absurd hPasses hNo⟩, fun hNo => absurd hCNN hNo⟩
            | false errorCode msg _ _ =>
              have hNotPasses : ¬ Intent.originHeaderPasses urlBoundary allowedOriginHostnames₀ (honoBoundary.header c (utf16 "origin")) := by
                rw [← hHdrMatch]
                exact not_originHeaderPasses_of_validated_false hValEns
              iunfold server.server.middleware.originValidation.OriginValidationResult.own at HresOwn
              icases HresOwn with ⟨%resLoc, %hResLoc, -, Hok, -, -, Hmessage, -, -⟩
              subst hResLoc
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              wp_load
              wp_pures
              wp_apply (wp_checkReference_value c _ hCNN.1 hCNN.2) $$ [] with -
              · itrivial
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              wp_load
              wp_pures
              let errEntries : List (List UInt16 × Unknown) :=
                [(utf16 "code", .number (-32000)),
                 (utf16 "message", .string msg)]
              wp_apply (wp_objectLit (GF := GF) (es := errEntries)
                (ws := [il_val(#(.int (-32000))), il_val(#(.str16 msg))])
                (by simp only [errEntries, List.map_cons, List.map_nil]; decide) ?_) $$ []
              · rfl
              · simp only [errEntries, List.map_cons, List.map_nil, unknownList, unknownAt]
                itrivial
              iintro %errLoc #HerrUnknown
              wp_pures
              let bodyEntries : List (List UInt16 × Unknown) :=
                [(utf16 "jsonrpc", .string (utf16 "2.0")),
                 (utf16 "error", .object errEntries),
                 (utf16 "id", .null)]
              wp_apply (wp_objectLit (GF := GF) (es := bodyEntries)
                (ws := [il_val(#(.str16 (utf16 "2.0"))), il_val(#(.loc errLoc)), il_val(null)])
                (by simp only [bodyEntries, List.map_cons, List.map_nil]; decide) ?_) $$ []
              · rfl
              · simp only [bodyEntries, List.map_cons, List.map_nil, unknownList]
                isplitr
                · iunfold unknownAt; itrivial
                isplitl []
                · iexact HerrUnknown
                isplitr
                · iunfold unknownAt; itrivial
                · itrivial
              iintro %bodyLoc #HbodyUnknown
              wp_pures
              have hJson := h_json_1 Unit Unit (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) effOwn
                c il_val(#(.loc bodyLoc)) (.object bodyEntries) (some (403 : Int)) none s₀
              simp only [optionVal] at hJson
              wp_apply hJson $$ [Heff] with %jsonRet %eff₁ ⟨-, Heff₁, %hJsonEns⟩
              · isplitl []
                · iexact HbodyUnknown
                isplitl [Heff]
                · iexact Heff
                · ipureintro; trivial
              dsimp only [Context.json_1.ensures] at hJsonEns
              have hPayload : Intent.isForbiddenJsonRpcErrorPayload (.object bodyEntries) := by
                refine ⟨bodyEntries, errEntries, msg, rfl, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [bodyEntries, List.lookup]; rfl
                · simp only [bodyEntries, List.lookup]
                  rw [show (utf16 "error" == utf16 "jsonrpc") = false by decide]
                  rfl
                · simp only [errEntries, List.lookup]; rfl
                · simp only [errEntries, List.lookup]
                  rw [show (utf16 "message" == utf16 "code") = false by decide]
                  rfl
                · simp only [bodyEntries, List.lookup]
                  rw [show (utf16 "id" == utf16 "jsonrpc") = false by decide,
                      show (utf16 "id" == utf16 "error") = false by decide]
                  rfl
              ihave HcanYield := canYield_intro γ I afterCall task $$ [Howes Heff₁]
              · iframe Howes
                iexists eff₁
                iframe Heff₁
                ipureintro
                exact ⟨fun _ => ⟨fun hP => absurd hP hNotPasses, fun _ => ⟨.object bodyEntries, hPayload, hJsonEns⟩⟩, fun hNo => absurd hCNN hNo⟩
              wp_pures
              wp_bind (&throwOutT _ _ _)
              iapply wp_throwOutT_return
              wp_pures
              iapply (wp_normalize_unit_ret jsonRet (fun r => iprop(locked γ ∗ I ∗ canYield γ I task ∗ valuePost r)))
              iframe Hlocked HI HcanYield
              by_cases hJsonUnit : jsonRet = il_val(#())
              · simp only [hJsonUnit, beq_self_eq_true, ite_true]
                iexists none
                ipureintro
                exact ⟨rfl, fun _ hP => absurd hP hNotPasses⟩
              · have hNotUnit : (jsonRet == il_val(#())) = false := by simp [hJsonUnit]
                simp only [hNotUnit, Bool.false_eq_true, ite_false]
                iexists (some jsonRet)
                ipureintro
                exact ⟨rfl, fun _ hP => absurd hP hNotPasses⟩
          · exact False.elim hValThrows
        · wp_apply (wp_checkReference_native c (some "req") "get") $$ [] with %ref1 Href1
          · itrivial
          icases Href1 with (%hOk1 | ⟨%err1, %hErr1⟩)
          · exact False.elim (hCNN ⟨hOk1.1, hOk1.2.1⟩)
          · obtain ⟨-, hRef1⟩ := hErr1
            subst hRef1
            wp_pures
            wp_bind (&throwOutT _ _ _)
            iapply (wp_throwOutT_throw_afterCall γ turn task err1 I afterCall) $$ Hlock Hlocked HI Howes [Heff]
            iexists s₀
            iframe Heff
            ipureintro
            exact ⟨fun hY => absurd hY hCNN, fun _ => rfl⟩
      · iintro %promise Hlocked HI Hafter Hpending
        icases Hafter with ⟨%s₁, Heff₁, %hEffRel⟩
        wp_pures
        imodintro
        iapply HcallPost
        iframe Hlocked HI
        ileft
        iexists s₁, promise, (Intent.honoOriginPromisePred urlBoundary (honoBoundary.header c (utf16 "origin")) allowedOriginHostnames₀ s₀ c nextRel)
        iframe Heff₁ Hpending
        ipureintro
        exact ⟨rfl, _, rfl, hEffRel, fun _ hP => hP⟩
    · isplit <;> first | iexact Hlock | iexact Harr
  ipureintro
  intro s₀ c nextRel s₁ outcome hRet
  exact hRet

theorem originValidation.wp_proof
    (h_validateOriginHeader : server.server.middleware.originValidation.validateOriginHeader.spec (GF := GF))
    (_h_header_2 : HonoRequest.header_2.spec (GF := GF))
    (_h_req : Context.req.spec (GF := GF))
    (h_json_1 : Context.json_1.spec (GF := GF)) :
    originValidation.spec (GF := GF) :=
  originValidation.wp_core h_validateOriginHeader h_json_1

end

end McpMiddlewareHono.src.middleware.originValidation
