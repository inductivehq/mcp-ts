import McpMiddlewareNode.TypeLemmas
import McpMiddlewareNode.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareNode.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareNode.Spec.server.server.middleware.originValidation.validateOriginHeader
import McpMiddlewareNode.Triple.IncomingHttpHeaders.Triples.Defs
import McpMiddlewareNode.Spec.IncomingHttpHeaders.origin
import McpMiddlewareNode.Triple.IncomingMessage.Triples.Defs
import McpMiddlewareNode.Spec.IncomingMessage.headers
import McpMiddlewareNode.Triple.ServerResponse.Triples.Defs
import McpMiddlewareNode.Spec.ServerResponse.writeHead_2
import McpMiddlewareNode.Triple.Writable.Triples.Defs
import McpMiddlewareNode.Spec.Writable.end_2
import InductiveLean.TypeScript.Standard.JSON.stringify

namespace McpMiddlewareNode.src.middleware.originValidation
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

theorem originValidation.wp_core
    (h_validateOriginHeader : server.server.middleware.originValidation.validateOriginHeader.spec (GF := GF))
    (h_writeHead_2 : ServerResponse.writeHead_2.spec (GF := GF))
    (h_end_2 : Writable.end_2.spec (GF := GF))
    (h_stringify : Standard.JSON.stringify.spec (GF := GF)) :
    originValidation.spec (GF := GF) := by
  intro urlBoundary nodeBoundary effOwn hUrlContract hNodeContract allowedOriginHostnames allowedOriginHostnames₀
  obtain ⟨hHeaders, -, hOrigin⟩ := hNodeContract
  iintro %post ⟨Harr, -⟩ Hpost
  ihave #Harr := Harr
  wp_rec
  wp_pures
  imodintro
  ispecialize Hpost $$ %_ %(fun s₀ req res s₁ outcome =>
    Intent.nodeOriginGuardRelation urlBoundary (nodeBoundary.originHeader req) allowedOriginHostnames₀ s₀ req res s₁ outcome)
  iapply Hpost
  isplitl [Harr]
  · iexact Harr
  isplitr
  · iapply (fnAtET2_intro (effOwn := effOwn)
      (firstArgumentOwn := valueElem fun m => m)
      (secondArgumentOwn := valueElem fun m => m)
      (resultOwn := valueElem fun m => il_val(#(.bool m)))
      (relation := fun s₀ req res s₁ outcome =>
        Intent.nodeOriginGuardRelation urlBoundary (nodeBoundary.originHeader req) allowedOriginHostnames₀ s₀ req res s₁ outcome)
      iprop(arrayAt allowedOriginHostnames Perm.frozen.dfrac strElem allowedOriginHostnames₀))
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
        wp_apply (hOrigin headersVal) $$ [] with %hdrVal %hOrigEq
        · ipureintro; trivial
        wp_pures
        have hHdrMatch : hdrVal = nodeBoundary.originHeader req := by
          dsimp only at hHdrEq hOrigEq
          rw [hOrigEq, hHdrEq]; rfl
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
          | true orig hostname =>
            have hPasses : Intent.originHeaderPasses urlBoundary allowedOriginHostnames₀ (nodeBoundary.originHeader req) := by
              rw [← hHdrMatch]
              exact originHeaderPasses_of_validated_true hValEns
            iunfold server.server.middleware.originValidation.OriginValidationResult.own at HresOwn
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
            have hNotPasses : ¬ Intent.originHeaderPasses urlBoundary allowedOriginHostnames₀ (nodeBoundary.originHeader req) := by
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

theorem originValidation.wp_proof
    (h_validateOriginHeader : server.server.middleware.originValidation.validateOriginHeader.spec (GF := GF))
    (_h_origin : IncomingHttpHeaders.origin.spec (GF := GF))
    (_h_headers : IncomingMessage.headers.spec (GF := GF))
    (h_writeHead_2 : ServerResponse.writeHead_2.spec (GF := GF))
    (h_end_2 : Writable.end_2.spec (GF := GF))
    (h_stringify : Standard.JSON.stringify.spec (GF := GF)) :
    originValidation.spec (GF := GF) :=
  originValidation.wp_core h_validateOriginHeader h_writeHead_2 h_end_2 h_stringify

end

end McpMiddlewareNode.src.middleware.originValidation
