import McpMiddlewareNode.TypeLemmas
import McpMiddlewareNode.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareNode.Spec.src.middleware.hostHeaderValidation.hostHeaderValidation
import McpMiddlewareNode.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareNode.Spec.server.server.middleware.hostHeaderValidation.validateHostHeader
import McpMiddlewareNode.Triple.IncomingHttpHeaders.Triples.Defs
import McpMiddlewareNode.Spec.IncomingHttpHeaders.host
import McpMiddlewareNode.Triple.IncomingMessage.Triples.Defs
import McpMiddlewareNode.Spec.IncomingMessage.headers
import McpMiddlewareNode.Triple.ServerResponse.Triples.Defs
import McpMiddlewareNode.Spec.ServerResponse.writeHead_2
import McpMiddlewareNode.Triple.Writable.Triples.Defs
import McpMiddlewareNode.Spec.Writable.end_2
import InductiveLean.TypeScript.Standard.JSON.stringify

namespace McpMiddlewareNode.src.middleware.hostHeaderValidation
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
    (h_writeHead_2 : ServerResponse.writeHead_2.spec (GF := GF))
    (h_end_2 : Writable.end_2.spec (GF := GF))
    (h_stringify : Standard.JSON.stringify.spec (GF := GF)) :
    hostHeaderValidation.spec (GF := GF) := by
  intro urlBoundary nodeBoundary effOwn hUrlContract hNodeContract allowedHostnames allowedHostnames₀
  obtain ⟨hHeaders, hHost, -⟩ := hNodeContract
  iintro %post ⟨Harr, -⟩ Hpost
  ihave #Harr := Harr
  wp_rec
  wp_pures
  imodintro
  ispecialize Hpost $$ %_ %(fun s₀ req res s₁ outcome =>
    Intent.nodeHostGuardRelation urlBoundary (nodeBoundary.hostHeader req) allowedHostnames₀ s₀ req res s₁ outcome)
  iapply Hpost
  isplitl [Harr]
  · iexact Harr
  isplitr
  · iapply (fnAtET2_intro (effOwn := effOwn)
      (firstArgumentOwn := valueElem fun m => m)
      (secondArgumentOwn := valueElem fun m => m)
      (resultOwn := valueElem fun m => il_val(#(.bool m)))
      (relation := fun s₀ req res s₁ outcome =>
        Intent.nodeHostGuardRelation urlBoundary (nodeBoundary.hostHeader req) allowedHostnames₀ s₀ req res s₁ outcome)
      iprop(arrayAt allowedHostnames Perm.frozen.dfrac strElem allowedHostnames₀))
    · intro s₀ req req₀ res res₀
      iintro %callPost ⟨#Harr, Heff, %hreq, %hres⟩ HcallPost
      subst hreq hres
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
        have hHdrMatch : hdrVal = nodeBoundary.hostHeader req := by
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
            have hPasses : Intent.hostHeaderPasses urlBoundary allowedHostnames₀ (nodeBoundary.hostHeader req) := by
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
            (try wp_if_true)
            imodintro
            iapply HcallPost
            ileft
            iexists s₀, il_val(#(.bool true)), true
            iframe Heff
            isplitr
            · ipureintro
              refine ⟨rfl, ⟨fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun hNo => absurd hPasses hNo⟩, fun hNo => absurd hReqNN hNo⟩⟩
            · ipureintro; rfl
          | false errorCode msg _ _ =>
            have hNotPasses : ¬ Intent.hostHeaderPasses urlBoundary allowedHostnames₀ (nodeBoundary.hostHeader req) := by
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
            (try wp_if_false)
            wp_pures
            by_cases hResNN : Intent.IsNonNullish res
            · wp_apply (wp_checkReference_value res _ hResNN.1 hResNN.2) $$ [] with -
              · itrivial
              wp_pures
              let hdrEntries : List (List UInt16 × Unknown) :=
                [(utf16 "Content-Type", .string (utf16 "application/json"))]
              wp_apply (wp_objectLit (GF := GF) (es := hdrEntries)
                (ws := [il_val(#(.str16 (utf16 "application/json")))])
                (by simp only [hdrEntries, List.map_cons, List.map_nil]; decide) ?_) $$ []
              · rfl
              · simp only [hdrEntries, List.map_cons, List.map_nil, unknownList, unknownAt]
                itrivial
              iintro %headersLoc #HheadersUnknown
              wp_pures
              wp_apply (h_writeHead_2 Unit (fun _ _ => iprop(True)) effOwn res 403 il_val(#(.loc headersLoc)) (.object hdrEntries) s₀) $$ [Heff] with %whRet %eff₁ ⟨-, Heff₁, %hWhEns⟩
              · isplitl []
                · iexact HheadersUnknown
                isplitl [Heff]
                · iexact Heff
                · ipureintro; trivial
              dsimp only [ServerResponse.writeHead_2.ensures] at hWhEns
              wp_pures
              wp_apply (wp_checkReference_value res _ hResNN.1 hResNN.2) $$ [] with -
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
              have hStr := h_stringify il_val(#(.loc bodyLoc)) (.object bodyEntries) none il_val(undefined) .undefined
              simp only [optionVal] at hStr
              wp_apply hStr $$ [] with %jsonStr ⟨-, -, %hJsonStrEq⟩
              · isplitl []
                · iexact HbodyUnknown
                isplitr
                · iunfold unknownAt; ipureintro; rfl
                · ipureintro
                  refine ⟨?_, rfl, rfl⟩
                  simp only [bodyEntries, errEntries, JsonSafe, Json.entriesSafe, Json.valueSafe, Json.isIndexKey, Json.safeInt]
                  decide
              dsimp only [Json.stringifyEnsures] at hJsonStrEq
              wp_pures
              wp_apply (h_end_2 effOwn res il_val(#(.str16 jsonStr)) (.string jsonStr) il_val(undefined) none eff₁) $$ [Heff₁] with %endRet %eff₂ ⟨-, Heff₂, %hEndEns⟩
              · isplitr
                · iunfold unknownAt; ipureintro; rfl
                isplitr
                · unfold nullable; ipureintro; rfl
                isplitl [Heff₁]
                · iexact Heff₁
                · ipureintro; trivial
              dsimp only [Writable.end_2.ensures] at hEndEns
              wp_pures
              imodintro
              iapply HcallPost
              ileft
              iexists eff₂, il_val(#(.bool false)), false
              iframe Heff₂
              isplitr
              · ipureintro
                refine ⟨rfl, ⟨fun _ => ⟨fun hP => absurd hP hNotPasses, fun _ => ⟨fun _ => ⟨rfl, .object hdrEntries, .object bodyEntries, rfl, ?_, ?_⟩, fun hNo => absurd hResNN hNo⟩⟩, fun hNo => absurd hReqNN hNo⟩⟩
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
                · rw [hEndEns, hWhEns, hJsonStrEq, List.append_assoc]
                  rfl
              · ipureintro; rfl
            · wp_apply (wp_checkReference_native res (some "writeHead") "call") $$ [] with %ref3 Href3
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
  intro s₀ req res s₁ outcome hRel
  exact hRel

theorem hostHeaderValidation.wp_proof
    (h_validateHostHeader : server.server.middleware.hostHeaderValidation.validateHostHeader.spec (GF := GF))
    (_h_host : IncomingHttpHeaders.host.spec (GF := GF))
    (_h_headers : IncomingMessage.headers.spec (GF := GF))
    (h_writeHead_2 : ServerResponse.writeHead_2.spec (GF := GF))
    (h_end_2 : Writable.end_2.spec (GF := GF))
    (h_stringify : Standard.JSON.stringify.spec (GF := GF)) :
    hostHeaderValidation.spec (GF := GF) :=
  hostHeaderValidation.wp_core h_validateHostHeader h_writeHead_2 h_end_2 h_stringify

end

end McpMiddlewareNode.src.middleware.hostHeaderValidation
