import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs
import McpServerMiddleware.Spec.src.server.middleware.hostHeaderValidation.hostHeaderValidationResponse
import McpServerMiddleware.Spec.src.server.middleware.hostHeaderValidation.validateHostHeader
import McpServerMiddleware.Triple.Headers.Triples.Defs
import McpServerMiddleware.Spec.Headers.get
import McpServerMiddleware.Triple.Request.Triples.Defs
import McpServerMiddleware.Spec.Request.headers
import McpServerMiddleware.Triple.Response.Triples.Defs
import McpServerMiddleware.Spec.Response.json

namespace McpServerMiddleware.src.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in
theorem hostHeaderPasses_of_validated_true {urlBoundary : Web.UrlBoundary}
    {headerValue : Option (List UInt16)} {allowedHostnames₀ : List (List UInt16)}
    {hostname : List UInt16}
    (hValidated : validateHostHeader.ensures urlBoundary
      { old := { hostHeader := some headerValue, allowedHostnames := allowedHostnames₀ },
        ret := HostHeaderValidationResult.Model.true hostname }) :
    Intent.hostHeaderPasses urlBoundary allowedHostnames₀ headerValue := by
  obtain ⟨hMissing, hAllowlist⟩ := hValidated
  rcases headerValue with _ | header
  · obtain ⟨_, _, _, hFalse⟩ := hMissing (Or.inr (Or.inl rfl))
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
theorem not_hostHeaderPasses_of_validated_false {urlBoundary : Web.UrlBoundary}
    {headerValue : Option (List UInt16)} {allowedHostnames₀ : List (List UInt16)}
    {errorCode message : List UInt16} {hostHeaderEcho hostnameEcho : Option (List UInt16)}
    (hValidated : validateHostHeader.ensures urlBoundary
      { old := { hostHeader := some headerValue, allowedHostnames := allowedHostnames₀ },
        ret := HostHeaderValidationResult.Model.false errorCode message hostHeaderEcho hostnameEcho }) :
    ¬ Intent.hostHeaderPasses urlBoundary allowedHostnames₀ headerValue := by
  obtain ⟨-, hAllowlist⟩ := hValidated
  rintro ⟨header, parsed, rfl, hNonempty, hAllowed⟩
  have hTrue := (hAllowlist header rfl hNonempty).1 parsed hAllowed
  cases hTrue

/-- The proof uses only the contracts that the spec assumes, not the trivial specs of the
externals. -/
theorem hostHeaderValidationResponse.wp_core
    (wp_validateHostHeader : validateHostHeader.spec (GF := GF)) :
    hostHeaderValidationResponse.spec (GF := GF) := by
  intro urlBoundary fetchBoundary hUrlContract hFetchContract permission request allowedHostnames allowedHostnames₀
  obtain ⟨hHeaders, hGet, hJson⟩ := hFetchContract
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  obtain ⟨hRequestNotNull, hRequestNotUndefined⟩ := hRequires
  wp_apply (wp_checkReference_value request _ hRequestNotNull hRequestNotUndefined) $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hHeaders request) $$ [] with %headersValue ⟨%hHeadersEnsures, %hHeadersNotNull, %hHeadersNotUndefined⟩
  · ipureintro
    trivial
  wp_pures
  wp_apply (wp_checkReference_value headersValue _ hHeadersNotNull hHeadersNotUndefined) $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hGet headersValue [0x68, 0x6F, 0x73, 0x74]) $$ [] with %headerValue %hGetEnsures
  · ipureintro
    trivial
  wp_pures
  have hValidate := wp_validateHostHeader urlBoundary hUrlContract permission (some headerValue)
    allowedHostnames allowedHostnames₀
  simp only [optionVal] at hValidate
  simp only [optionVal]
  wp_apply hValidate $$ [Harray] with %validated Hvalidated
  · isplitl [Harray]
    · iexact Harray
    · ipureintro
      trivial
  icases Hvalidated with (⟨%validatedValue, %validatedModel, %rfl, Harray, Hresult, %hValidated⟩ | ⟨%thrown, %rfl, -, %hThrows⟩)
  · cases validatedModel with
    | true hostname =>
      unfold HostHeaderValidationResult.own objId
      icases Hresult with ⟨%location, %rfl, Hid, Hok, Hhostname⟩
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists none
      isplitr
      · ipureintro
        rfl
      · iframe Harray
        ipureintro
        have hHeaderValue : headerValue = fetchBoundary.requestHeader request [0x68, 0x6F, 0x73, 0x74] :=
          Web.FetchBoundary.requestHeader_of_steps hHeadersEnsures hGetEnsures
        have hPasses := hostHeaderPasses_of_validated_true hValidated
        rw [hHeaderValue] at hPasses
        exact ⟨fun _ => rfl, fun hNotPasses => absurd hPasses hNotPasses⟩
    | false errorCode message hostHeaderEcho hostnameEcho =>
      unfold HostHeaderValidationResult.own objId
      icases Hresult with ⟨%location, %rfl, Hid, Hok, HerrorCode, %hErrorCode, Hmessage, HhostHeader, Hhostname⟩
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      wp_apply (wp_objectLit (es := [(utf16 "code", Unknown.number (-32000)), (utf16 "message", Unknown.string message)]) (ws := [il_val(#(.int (-32000))), il_val(#(.str16 message))]) (by simp only [List.map_cons, List.map_nil]; decide) ?_) $$ [] with %innerLocation HinnerObject
      · rfl
      · simp only [List.map_cons, List.map_nil, unknownList, unknownAt]
        itrivial
      wp_pures
      wp_apply (wp_objectLit (es := [(utf16 "jsonrpc", Unknown.string (utf16 "2.0")),
          (utf16 "error", Unknown.object [(utf16 "code", Unknown.number (-32000)), (utf16 "message", Unknown.string message)]),
          (utf16 "id", Unknown.null)])
        (ws := [il_val(#(.str16 (utf16 "2.0"))), il_val(#(.loc innerLocation)), il_val(null)]) (by simp only [List.map_cons, List.map_nil]; decide) ?_) $$ [HinnerObject] with %dataLocation HdataObject
      · rfl
      · simp only [List.map_cons, List.map_nil, unknownList, unknownAt]
        isplit
        · ipureintro
          trivial
        · isplitl [HinnerObject]
          · iexact HinnerObject
          · isplit
            · ipureintro
              trivial
            · itrivial
      wp_pures
      wp_apply (wp_objectLit (es := [(utf16 "Content-Type", Unknown.string (utf16 "application/json"))])
        (ws := [il_val(#(.str16 (utf16 "application/json")))]) (by simp only [List.map_cons, List.map_nil]; decide) ?_) $$ [] with %headersLocation HheadersObject
      · rfl
      · simp only [List.map_cons, List.map_nil, unknownList, unknownAt]
        itrivial
      wp_pures
      wp_apply (wp_objectLit (es := [(utf16 "status", Unknown.number 403),
          (utf16 "headers", Unknown.object [(utf16 "Content-Type", Unknown.string (utf16 "application/json"))])])
        (ws := [il_val(#(.int 403)), il_val(#(.loc headersLocation))]) (by simp only [List.map_cons, List.map_nil]; decide) ?_) $$ [HheadersObject] with %initLocation HinitObject
      · rfl
      · simp only [List.map_cons, List.map_nil, unknownList, unknownAt]
        isplit
        · ipureintro
          trivial
        · isplitl [HheadersObject]
          · iexact HheadersObject
          · itrivial
      wp_pures
      wp_apply (hJson (il_val(#(.loc dataLocation)))
        (Unknown.object [(utf16 "jsonrpc", Unknown.string (utf16 "2.0")),
          (utf16 "error", Unknown.object [(utf16 "code", Unknown.number (-32000)), (utf16 "message", Unknown.string message)]),
          (utf16 "id", Unknown.null)])
        (il_val(#(.loc initLocation)))
        (Unknown.object [(utf16 "status", Unknown.number 403),
          (utf16 "headers", Unknown.object [(utf16 "Content-Type", Unknown.string (utf16 "application/json"))])]))
        $$ [HdataObject HinitObject] with %response ⟨-, -, %hJsonEnsures⟩
      · isplitl [HdataObject]
        · iexact HdataObject
        · isplitl [HinitObject]
          · iexact HinitObject
          · ipureintro
            trivial
      wp_pures
      imodintro
      iapply Hpost
      ileft
      iexists some response
      isplitr
      · ipureintro
        rfl
      · iframe Harray
        ipureintro
        have hHeaderValue : headerValue = fetchBoundary.requestHeader request [0x68, 0x6F, 0x73, 0x74] :=
          Web.FetchBoundary.requestHeader_of_steps hHeadersEnsures hGetEnsures
        have hNotPasses := not_hostHeaderPasses_of_validated_false hValidated
        rw [hHeaderValue] at hNotPasses
        refine ⟨fun hPasses => absurd hPasses hNotPasses, fun _ => ⟨response, rfl, _, _, hJsonEnsures, ?_, ?_, ?_, ?_⟩⟩
        · rfl
        · rfl
        · rfl
        · rfl
  · exact absurd hThrows (by simp)

theorem hostHeaderValidationResponse.wp_proof
    (wp_validateHostHeader : validateHostHeader.spec (GF := GF))
    (_h_get : Headers.get.spec (GF := GF)) (_h_headers : Request.headers.spec (GF := GF))
    (_h_json : Response.json.spec (GF := GF)) :
    hostHeaderValidationResponse.spec (GF := GF) :=
  hostHeaderValidationResponse.wp_core wp_validateHostHeader

end

end McpServerMiddleware.src.server.middleware.hostHeaderValidation
