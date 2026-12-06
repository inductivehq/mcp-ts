import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs
import McpServerMiddleware.Spec.src.server.middleware.originValidation.originValidationResponse
import McpServerMiddleware.Spec.src.server.middleware.originValidation.validateOriginHeader
import McpServerMiddleware.Triple.Headers.Triples.Defs
import McpServerMiddleware.Spec.Headers.get
import McpServerMiddleware.Triple.Request.Triples.Defs
import McpServerMiddleware.Spec.Request.headers
import McpServerMiddleware.Triple.Response.Triples.Defs
import McpServerMiddleware.Spec.Response.json

namespace McpServerMiddleware.src.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in
theorem originValidationResponse.passes_of_true (urlBoundary : Web.UrlBoundary)
    (allowedOriginHostnames : List (List UInt16)) (originHeader : Option (List UInt16))
    (origin hostname : Option (List UInt16))
    (hEnsures : validateOriginHeader.ensures urlBoundary
      ⟨⟨some originHeader, allowedOriginHostnames⟩, .true origin hostname⟩) :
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
theorem originValidationResponse.not_passes_of_false (urlBoundary : Web.UrlBoundary)
    (allowedOriginHostnames : List (List UInt16)) (originHeader : Option (List UInt16))
    (errorCode message : List UInt16) (originHeaderEcho hostname : Option (List UInt16))
    (hEnsures : validateOriginHeader.ensures urlBoundary
      ⟨⟨some originHeader, allowedOriginHostnames⟩, .false errorCode message originHeaderEcho hostname⟩) :
    ¬ Intent.originHeaderPasses urlBoundary allowedOriginHostnames originHeader := by
  obtain ⟨hAbsent, -, hRules⟩ := hEnsures
  rintro (hNone | hEmpty | ⟨header, parsed, hHeader, hParse, hHostname, hAllowlisted⟩)
  · subst hNone
    obtain ⟨_, _, hContradiction⟩ := hAbsent (Or.inr (Or.inl rfl))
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

theorem originValidationResponse.wp_of_validateOriginHeader
    (wp_validateOriginHeader : validateOriginHeader.spec (GF := GF)) :
    originValidationResponse.spec (GF := GF) := by
  intro urlBoundary fetchBoundary hUrl hFetch permission request allowedOriginHostnames
    allowedOriginHostnames₀
  obtain ⟨hHeaders, hGet, hJson⟩ := hFetch
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_rec
  wp_pures
  wp_apply wp_checkReference_value request _ hRequires.1 hRequires.2 $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hHeaders request) $$ [] with %headersValue %hHeadersEnsures
  · ipureintro
    trivial
  wp_pures
  wp_apply wp_checkReference_value headersValue _ hHeadersEnsures.2.1 hHeadersEnsures.2.2 $$ [] with -
  · itrivial
  wp_pures
  wp_apply (hGet headersValue [0x6f, 0x72, 0x69, 0x67, 0x69, 0x6e]) $$ [] with %originHeader %hGetEnsures
  · ipureintro
    trivial
  wp_pures
  rw [show optionVal il_val(null) (fun x => il_val(#(.str16 x))) originHeader =
    optionVal il_val(undefined) (fun x => optionVal il_val(null) (fun x => il_val(#(.str16 x))) x)
      (some originHeader) from rfl]
  wp_apply (wp_validateOriginHeader urlBoundary hUrl permission (some originHeader) allowedOriginHostnames allowedOriginHostnames₀) $$ [Harray] with %validationOutcome Hvalidation
  · isplit
    · iexact Harray
    · ipureintro
      trivial
  icases Hvalidation with (⟨%resultValue, %resultModel, %hResult, Harray, Hresult, %hEnsures⟩ |
    ⟨%thrown, %hThrown, Harray, %hFalse⟩)
  · subst hResult
    wp_pures
    cases resultModel with
    | true origin hostname =>
      unfold OriginValidationResult.own objId
      icases Hresult with ⟨%location, %hLocation, Hid, Hok, Horigin, Hhostname⟩
      subst hLocation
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
        have hHeaderEq : originHeader = fetchBoundary.requestHeader request (utf16 "origin") :=
          Web.FetchBoundary.requestHeader_of_steps hHeadersEnsures.1 hGetEnsures
        have hPasses := passes_of_true urlBoundary allowedOriginHostnames₀ originHeader origin hostname hEnsures
        refine ⟨fun _ => rfl, fun hNotPasses => ?_⟩
        rw [← hHeaderEq] at hNotPasses
        exact absurd hPasses hNotPasses
    | false errorCode message originHeaderEcho hostname =>
      unfold OriginValidationResult.own objId
      icases Hresult with ⟨%location, %hLocation, Hid, Hok, Hcode, %hCode, Hmessage, Horigin, Hhostname⟩
      subst hLocation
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
      have hErrorObject := wp_objectLit (GF := GF)
        (es := [([0x63, 0x6f, 0x64, 0x65], .number (-32000)), ([0x6d, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65], .string message)])
        (ws := [il_val(#(.int (-32000))), il_val(#(.str16 message))]) (by simp) rfl
      simp only [Unknown.entryVals] at hErrorObject
      wp_apply hErrorObject $$ [] with %errorCell HerrorObject
      · simp only [List.map, unknownList, unknownAt]
        itrivial
      wp_pures
      have hDataObject := wp_objectLit (GF := GF)
        (es := [([0x6a, 0x73, 0x6f, 0x6e, 0x72, 0x70, 0x63], .string [0x32, 0x2e, 0x30]), ([0x65, 0x72, 0x72, 0x6f, 0x72], .object [([0x63, 0x6f, 0x64, 0x65], .number (-32000)),
          ([0x6d, 0x65, 0x73, 0x73, 0x61, 0x67, 0x65], .string message)]), ([0x69, 0x64], .null)])
        (ws := [il_val(#(.str16 [0x32, 0x2e, 0x30])), il_val(#(.loc errorCell)), il_val(null)]) (by simp) rfl
      simp only [Unknown.entryVals] at hDataObject
      wp_apply hDataObject $$ [HerrorObject] with %dataCell HdataObject
      · simp only [List.map, unknownList, unknownAt]
        isplitl []
        · itrivial
        isplitl [HerrorObject]
        · iexact HerrorObject
        · itrivial
      wp_pures
      have hHeadersObject := wp_objectLit (GF := GF)
        (es := [([0x43, 0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d, 0x54, 0x79, 0x70, 0x65], .string [0x61, 0x70, 0x70, 0x6c, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6f, 0x6e, 0x2f, 0x6a, 0x73, 0x6f, 0x6e])])
        (ws := [il_val(#(.str16 [0x61, 0x70, 0x70, 0x6c, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6f, 0x6e, 0x2f, 0x6a, 0x73, 0x6f, 0x6e]))]) (by simp) rfl
      simp only [Unknown.entryVals] at hHeadersObject
      wp_apply hHeadersObject $$ [] with %headersCell HheadersObject
      · simp only [List.map, unknownList, unknownAt]
        itrivial
      wp_pures
      have hInitObject := wp_objectLit (GF := GF)
        (es := [([0x73, 0x74, 0x61, 0x74, 0x75, 0x73], .number 403), ([0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x73], .object [([0x43, 0x6f, 0x6e, 0x74, 0x65, 0x6e, 0x74, 0x2d, 0x54, 0x79, 0x70, 0x65], .string [0x61, 0x70, 0x70, 0x6c, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6f, 0x6e, 0x2f, 0x6a, 0x73, 0x6f, 0x6e])])])
        (ws := [il_val(#(.int 403)), il_val(#(.loc headersCell))]) (by simp) rfl
      simp only [Unknown.entryVals] at hInitObject
      wp_apply hInitObject $$ [HheadersObject] with %initCell HinitObject
      · simp only [List.map, unknownList, unknownAt]
        isplitl []
        · itrivial
        isplitl [HheadersObject]
        · iexact HheadersObject
        · itrivial
      wp_pures
      wp_apply (hJson (il_val(#(.loc dataCell))) _ (il_val(#(.loc initCell))) _) $$ [HdataObject HinitObject] with %response Hresponse
      · isplitl [HdataObject]
        · iexact HdataObject
        · isplitl [HinitObject]
          · iexact HinitObject
          · ipureintro
            trivial
      icases Hresponse with ⟨-, -, %hResponseEnsures⟩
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
        have hHeaderEq : originHeader = fetchBoundary.requestHeader request (utf16 "origin") :=
          Web.FetchBoundary.requestHeader_of_steps hHeadersEnsures.1 hGetEnsures
        have hNotPasses := not_passes_of_false urlBoundary allowedOriginHostnames₀ originHeader
          errorCode message originHeaderEcho hostname hEnsures
        rw [hHeaderEq] at hNotPasses
        exact ⟨fun hPasses => absurd hPasses hNotPasses,
          fun _ => ⟨response, rfl, _, _, hResponseEnsures, rfl, rfl, rfl, rfl⟩⟩
  · exact absurd hFalse id

theorem originValidationResponse.wp_proof
    (wp_validateOriginHeader : validateOriginHeader.spec (GF := GF))
    (_h_get : Headers.get.spec (GF := GF)) (_h_headers : Request.headers.spec (GF := GF))
    (_h_json : Response.json.spec (GF := GF)) :
    originValidationResponse.spec (GF := GF) :=
  originValidationResponse.wp_of_validateOriginHeader wp_validateOriginHeader

end

end McpServerMiddleware.src.server.middleware.originValidation
