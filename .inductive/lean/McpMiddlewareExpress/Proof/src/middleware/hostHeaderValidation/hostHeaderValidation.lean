import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Spec.src.middleware.hostHeaderValidation.hostHeaderValidation
import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.hostHeaderValidation.validateHostHeader
import McpMiddlewareExpress.Triple.IncomingHttpHeaders.Triples.Defs
import McpMiddlewareExpress.Spec.IncomingHttpHeaders.host
import McpMiddlewareExpress.Triple.IncomingMessage.Triples.Defs
import McpMiddlewareExpress.Spec.IncomingMessage.headers
import McpMiddlewareExpress.Triple.Response.Triples.Defs
import McpMiddlewareExpress.Spec.Response.json
import McpMiddlewareExpress.Spec.Response.status
import McpMiddlewareExpress.Triple.NextFunction.Triples.Defs
import McpMiddlewareExpress.Spec.NextFunction.call_1

namespace McpMiddlewareExpress.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false
section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in
private theorem hostHeaderPasses_of_validated_true {urlBoundary : Web.UrlBoundary}
    {headerValue : Option (List UInt16)} {allowedHostnames₀ : List (List UInt16)}
    {hostname : List UInt16}
    (hValidated : server.server.middleware.hostHeaderValidation.validateHostHeader.ensures urlBoundary
      { old := { hostHeader := headerValue.map some, allowedHostnames := allowedHostnames₀ },
        ret := server.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model.true hostname }) :
    Intent.hostHeaderPasses urlBoundary allowedHostnames₀ headerValue := by
  obtain ⟨hMissing, hAllowlist⟩ := hValidated
  rcases headerValue with _ | header
  · obtain ⟨_, _, _, hFalse⟩ := hMissing (Or.inl rfl)
    cases hFalse
  · by_cases hEmpty : header = []
    · subst hEmpty
      obtain ⟨_, _, _, hFalse⟩ := hMissing (Or.inr (Or.inr rfl))
      cases hFalse
    · by_cases hAllowed : ∃ parsed, Intent.hostHeaderAllowed urlBoundary allowedHostnames₀ header parsed
      · obtain ⟨parsed, hParsed⟩ := hAllowed
        exact ⟨header, parsed, rfl, hEmpty, hParsed⟩
      · obtain ⟨_, _, _, _, hFalse, _⟩ := (hAllowlist header rfl hEmpty).2 hAllowed
        cases hFalse

omit [Impls] in
private theorem not_hostHeaderPasses_of_validated_false {urlBoundary : Web.UrlBoundary}
    {headerValue : Option (List UInt16)} {allowedHostnames₀ : List (List UInt16)}
    {errorCode message : List UInt16} {hostHeaderEcho hostnameEcho : Option (List UInt16)}
    (hValidated : server.server.middleware.hostHeaderValidation.validateHostHeader.ensures urlBoundary
      { old := { hostHeader := headerValue.map some, allowedHostnames := allowedHostnames₀ },
        ret := server.server.middleware.hostHeaderValidation.HostHeaderValidationResult.Model.false errorCode message hostHeaderEcho hostnameEcho }) :
    ¬ Intent.hostHeaderPasses urlBoundary allowedHostnames₀ headerValue := by
  obtain ⟨-, hAllowlist⟩ := hValidated
  rintro ⟨header, parsed, rfl, hNonempty, hAllowed⟩
  have hTrue := (hAllowlist header rfl hNonempty).1 parsed hAllowed
  cases hTrue

theorem hostHeaderValidation.wp_core
    (h_validateHostHeader : server.server.middleware.hostHeaderValidation.validateHostHeader.spec (GF := GF))
    (h_json : Response.json.spec (GF := GF))
    (h_status : Response.status.spec (GF := GF))
    (h_call_1 : NextFunction.call_1.spec (GF := GF)) :
    hostHeaderValidation.spec (GF := GF) := by
  intro urlBoundary expressBoundary effOwn hUrlContract hExpressContract allowedHostnames allowedHostnames₀
  obtain ⟨hHeaders, hHost, -⟩ := hExpressContract
  iintro %post ⟨Harr, -⟩ Hpost
  ihave #Harr := Harr
  wp_rec
  wp_pures
  imodintro
  ispecialize Hpost $$ %_ %(fun s₀ req res next s₁ outcome =>
    Intent.expressHostMiddlewareRelation urlBoundary (expressBoundary.hostHeader req) allowedHostnames₀ s₀ req res next s₁ outcome)
  iapply Hpost
  isplitl [Harr]
  · iexact Harr
  isplitr
  · iapply (fnAtET3_intro (effOwn := effOwn)
      (firstArgumentOwn := valueElem fun m => m)
      (secondArgumentOwn := valueElem fun m => m)
      (thirdArgumentOwn := valueElem fun m => m)
      (resultOwn := unknownAt)
      (relation := fun s₀ req res next s₁ outcome =>
        Intent.expressHostMiddlewareRelation urlBoundary (expressBoundary.hostHeader req) allowedHostnames₀ s₀ req res next s₁ outcome)
      iprop(arrayAt allowedHostnames Perm.frozen.dfrac strElem allowedHostnames₀))
    · intro s₀ req req₀ res res₀ next next₀
      iintro %callPost ⟨#Harr, Heff, %hreq, %hres, %hnext⟩ HcallPost
      subst hreq hres hnext
      wp_pures
      by_cases hReqNN : Intent.IsNonNullish req
      · wp_apply (wp_checkReference_value req _ hReqNN.1 hReqNN.2) $$ [] with -
        · itrivial
        wp_pures
        wp_apply (hHeaders req) $$ [] with %headersVal ⟨%hHdrEq, %hHdrNN⟩
        · ipureintro; trivial
        wp_pures
        wp_apply (wp_checkReference_value headersVal _ hHdrNN.1 hHdrNN.2) $$ [] with -
        · itrivial
        wp_pures
        wp_apply (hHost headersVal) $$ [] with %hdrVal %hHostEq
        · ipureintro; trivial
        wp_pures
        have hHdrMatch : hdrVal = expressBoundary.hostHeader req := by
          dsimp only at hHdrEq hHostEq
          rw [hHostEq, hHdrEq]; rfl
        have hOpt : optionVal il_val(undefined) (fun x => il_val(#(.str16 x))) hdrVal =
            optionVal il_val(undefined) (fun x => optionVal il_val(null) (fun x => il_val(#(.str16 x))) x) (hdrVal.map some) :=
          hdrVal.rec rfl (fun _ => rfl)
        rw [hOpt]
        have hVal := h_validateHostHeader urlBoundary hUrlContract .frozen (hdrVal.map some) allowedHostnames allowedHostnames₀
        wp_apply hVal $$ [Harr] with %valRes HvalRes
        · isplitl [Harr]
          · iexact Harr
          · ipureintro; trivial
        icases HvalRes with (⟨%resVal, %resModel, %hRet, -, HresOwn, %hValEns⟩ | ⟨%thrown, %hThrow, -, %hValThrows⟩)
        · subst hRet
          wp_pures
          cases resModel with
          | true hostname =>
            have hPasses : Intent.hostHeaderPasses urlBoundary allowedHostnames₀ (expressBoundary.hostHeader req) := by
              rw [← hHdrMatch]
              exact hostHeaderPasses_of_validated_true hValEns
            iunfold server.server.middleware.hostHeaderValidation.HostHeaderValidationResult.own at HresOwn
            icases HresOwn with ⟨%resLoc, %hResLoc, -, Hok, -⟩
            subst hResLoc
            wp_pures
            wp_apply wp_checkReference_loc $$ [] with -
            · itrivial
            wp_pures
            wp_load
            wp_pures
            (try wp_if_false)
            wp_pures
            wp_apply (h_call_1 effOwn next il_val(undefined) .undefined s₀) $$ [Heff] with %eff₁ ⟨-, Heff₁, %hCallEns⟩
            · isplitr
              · iunfold unknownAt; ipureintro; rfl
              isplitl [Heff]
              · iexact Heff
              · ipureintro; trivial
            dsimp only [NextFunction.call_1.ensures] at hCallEns
            wp_pures
            simp only [beq_self_eq_true]
            wp_bind (if _ then _ else _)
            wp_if_true
            wp_pures
            imodintro
            iapply HcallPost
            ileft
            iexists eff₁, il_val(undefined), Unknown.undefined
            iframe Heff₁
            isplitr
            · ipureintro
              refine ⟨rfl, ⟨fun _ => ⟨fun _ => ⟨rfl, hCallEns⟩, fun hNo => absurd hPasses hNo⟩, fun hNo => absurd hReqNN hNo⟩⟩
            · iunfold unknownAt; ipureintro; rfl
          | false errorCode msg _ _ =>
            have hNotPasses : ¬ Intent.hostHeaderPasses urlBoundary allowedHostnames₀ (expressBoundary.hostHeader req) := by
              rw [← hHdrMatch]
              exact not_hostHeaderPasses_of_validated_false hValEns
            iunfold server.server.middleware.hostHeaderValidation.HostHeaderValidationResult.own at HresOwn
            icases HresOwn with ⟨%resLoc, %hResLoc, -, Hok, -, -, Hmessage, -, -⟩
            subst hResLoc
            wp_pures
            wp_apply wp_checkReference_loc $$ [] with -
            · itrivial
            wp_pures
            wp_load
            wp_pures
            (try wp_if_true)
            wp_pures
            by_cases hResNN : Intent.IsNonNullish res
            · wp_apply (wp_checkReference_value res _ hResNN.1 hResNN.2) $$ [] with -
              · itrivial
              wp_pures
              wp_apply (h_status Unit Unit Int (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
                (valueElem fun m => il_val(#(.int m))) effOwn some
                (fun v m n hn => by
                  iintro %rfl
                  ipureintro
                  cases hn
                  rfl)
                res il_val(#(.int 403)) 403 s₀) $$ [Heff] with %statusRet %eff₁ ⟨-, Heff₁, %hStatusEns, %hStatusNN⟩
              · isplitr
                · unfold valueElem; ipureintro; rfl
                isplitl [Heff]
                · iexact Heff
                · ipureintro; trivial
              have hEff₁ : eff₁ = s₀ ++ [.status 403] := hStatusEns 403 rfl
              wp_pures
              wp_apply (wp_checkReference_value statusRet _ hStatusNN.1 hStatusNN.2) $$ [] with -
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
              wp_apply (h_json Unit Unit (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) effOwn
                statusRet il_val(#(.loc bodyLoc)) (.object bodyEntries) eff₁) $$ [Heff₁] with %jsonRet %jsonRetM %eff₂ ⟨-, -, Heff₂, %hJsonEns⟩
              · isplitl []
                · iexact HbodyUnknown
                isplitl [Heff₁]
                · iexact Heff₁
                · ipureintro; trivial
              dsimp only [Response.json.ensures] at hJsonEns
              wp_pures
              simp only [beq_self_eq_true]
              wp_bind (if _ then _ else _)
              wp_if_true
              wp_pures
              imodintro
              iapply HcallPost
              ileft
              iexists eff₂, il_val(undefined), Unknown.undefined
              iframe Heff₂
              isplitr
              · ipureintro
                refine ⟨rfl, ⟨fun _ => ⟨fun hP => absurd hP hNotPasses, fun _ => ⟨fun _ => ⟨rfl, .object bodyEntries, ?_, ?_⟩, fun hNo => absurd hResNN hNo⟩⟩, fun hNo => absurd hReqNN hNo⟩⟩
                · refine ⟨bodyEntries, errEntries, msg, rfl, ?_, ?_, ?_, ?_, ?_⟩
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
                · rw [hJsonEns, hEff₁, List.append_assoc]; rfl
              · iunfold unknownAt; ipureintro; rfl
            · wp_apply (wp_checkReference_native res (some "status") "call") $$ [] with %ref3 Href3
              · itrivial
              icases Href3 with (⟨%hOk3⟩ | ⟨%err3, %hErr3⟩)
              · exact False.elim (hResNN ⟨hOk3.1, hOk3.2.1⟩)
              · obtain ⟨-, hRef3⟩ := hErr3
                subst hRef3
                wp_pures
                imodintro
                iapply HcallPost
                iright
                iexists s₀, err3
                iframe Heff
                ipureintro
                exact ⟨rfl, ⟨fun _ => ⟨fun hP => absurd hP hNotPasses, fun _ => ⟨fun hY => absurd hY hResNN, fun _ => ⟨err3, rfl, rfl⟩⟩⟩, fun hNo => absurd hReqNN hNo⟩⟩
        · exact False.elim hValThrows
      · wp_apply (wp_checkReference_native req (some "headers") "get") $$ [] with %ref1 Href1
        · itrivial
        icases Href1 with (⟨%hOk1⟩ | ⟨%err1, %hErr1⟩)
        · exact False.elim (hReqNN ⟨hOk1.1, hOk1.2.1⟩)
        · obtain ⟨-, hRef1⟩ := hErr1
          subst hRef1
          wp_pures
          imodintro
          iapply HcallPost
          iright
          iexists s₀, err1
          iframe Heff
          ipureintro
          exact ⟨rfl, ⟨fun hY => absurd hY hReqNN, fun _ => ⟨err1, rfl, rfl⟩⟩⟩
    · iexact Harr
  ipureintro
  intro s₀ req res next s₁ outcome hRel
  exact hRel

theorem hostHeaderValidation.wp_proof
    (h_validateHostHeader : server.server.middleware.hostHeaderValidation.validateHostHeader.spec (GF := GF))
    (_h_host : IncomingHttpHeaders.host.spec (GF := GF))
    (_h_headers : IncomingMessage.headers.spec (GF := GF))
    (h_json : Response.json.spec (GF := GF))
    (h_status : Response.status.spec (GF := GF))
    (h_call_1 : NextFunction.call_1.spec (GF := GF)) :
    hostHeaderValidation.spec (GF := GF) :=
  hostHeaderValidation.wp_core h_validateHostHeader h_json h_status h_call_1

end

end McpMiddlewareExpress.src.middleware.hostHeaderValidation
