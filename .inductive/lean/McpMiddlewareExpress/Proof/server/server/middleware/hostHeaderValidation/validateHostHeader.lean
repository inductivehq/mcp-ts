import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.hostHeaderValidation.validateHostHeader
import McpMiddlewareExpress.Triple.URL.Triples.Defs
import McpMiddlewareExpress.Spec.URL.hostname
import McpMiddlewareExpress.Spec.URL.new

namespace McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false
section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- The proof uses only the `UrlContract` that the spec assumes, not the trivial specs of the
externals. -/
theorem validateHostHeader.wp_core : validateHostHeader.spec (GF := GF) := by
  intro urlBoundary hContract permission hostHeader allowedHostnames allowedHostnames₀
  obtain ⟨hNew, hHostname, -⟩ := hContract
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_rec
  by_cases hAbsent : Intent.HeaderAbsent hostHeader
  · rcases hAbsent with rfl | rfl | rfl <;>
    · wp_pures
      wp_apply HostHeaderValidationResult.false.wp_alloc $$ [] with %location ⟨Hid, Hok, HerrorCode, Hmessage, HhostHeader, Hhostname⟩
      · itrivial
      wp_pures
      wp_store
      wp_store
      wp_store
      wp_store
      wp_store
      wp_pures
      have hCells := HostHeaderValidationResult.false.toPermCells (GF := GF) permission
        (hostHeader := none) (hostname := none) (l := location)
        (errorCode := [0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x5F, 0x68, 0x6F, 0x73, 0x74])
        (message := [0x4D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x20, 0x48, 0x6F, 0x73, 0x74, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72])
      simp only [optionVal] at hCells
      imod hCells $$ Hid Hok HerrorCode [] Hmessage HhostHeader Hhostname with Hresult
      · ipureintro
        simp
      imodintro
      iapply Hpost
      ileft
      iexists _, _
      isplitr
      · ipureintro
        rfl
      · iframe Harray Hresult
        ipureintro
        refine ⟨fun _ => ⟨_, none, none, rfl⟩, ?_⟩
        intro header hHeader hNonempty
        simp_all
  · obtain ⟨header, rfl, hNonempty⟩ : ∃ header, hostHeader = some (some header) ∧ header ≠ [] := by
      rcases hostHeader with _ | _ | header
      · exact absurd (Or.inl rfl) hAbsent
      · exact absurd (Or.inr (Or.inl rfl)) hAbsent
      · rcases header with _ | header
        · exact absurd (Or.inr (Or.inr rfl)) hAbsent
        · exact ⟨_, rfl, by simp⟩
    wp_pures
    simp only [hNonempty, decide_false]
    wp_pures
    wp_alloc hostnameCell with Hhostname
    wp_pures
    wp_apply wp_tryCatch
    wp_pures
    wp_apply (hNew ([0x68, 0x74, 0x74, 0x70, 0x3A, 0x2F, 0x2F] ++ header) il_val(undefined) Unknown.undefined) $$ [] with %outcome Houtcome
    · isplit
      · unfold unknownAt
        ipureintro
        rfl
      · ipureintro
        trivial
    icases Houtcome with (⟨%parsedValue, %rfl, -, %hEnsures⟩ | ⟨%thrown, %rfl, -, %hThrows⟩)
    · obtain ⟨hNotNull, hNotUndefined, parsed, hParse, hOfVal⟩ := hEnsures
      wp_pures
      wp_apply (wp_checkReference_value parsedValue _ hNotNull hNotUndefined) $$ [] with -
      · itrivial
      wp_pures
      wp_apply (hHostname parsedValue) $$ [] with %hostnameUnits %hHostnameEnsures
      · ipureintro
        simp [InductiveLean.Web.UrlBoundary.validUrl, hOfVal]
      wp_pures
      wp_store
      have hHostnameEq : hostnameUnits = parsed.hostname := hHostnameEnsures parsed hOfVal
      subst hHostnameEq
      iapply wp_catch_post_execute
      imodintro
      wp_pures
      wp_apply wp_checkReference_loc $$ [] with -
      · itrivial
      wp_pures
      wp_load
      wp_pures
      wp_apply (wp_arrayIncludes (κ := List UInt16) (location := allowedHostnames) (fraction := permission.dfrac) (elementOwn := strElem) (models := allowedHostnames₀) parsed.hostname) $$ [Harray] with Harray
      · iexact Harray
      by_cases hMember : parsed.hostname ∈ allowedHostnames₀
      · simp only [hMember, decide_true]
        wp_pures
        wp_apply HostHeaderValidationResult.true.wp_alloc $$ [] with %location ⟨Hid, Hok, Hresultname⟩
        · itrivial
        wp_pures
        wp_store
        wp_load
        wp_store
        wp_pures
        imod HostHeaderValidationResult.true.toPermCells permission (hostname := parsed.hostname) $$ Hid Hok Hresultname with Hresult
        imodintro
        iapply Hpost
        ileft
        iexists _, _
        isplitr
        · ipureintro
          rfl
        · iframe Harray Hresult
          ipureintro
          have hParseHttp : urlBoundary.parse (utf16 "http://" ++ header) = some parsed := hParse
          refine ⟨fun hAbsentHeader => absurd hAbsentHeader hAbsent, ?_⟩
          intro headerCopy hHeaderEq _
          have hCopy : headerCopy = header := by simpa using hHeaderEq.symm
          subst hCopy
          refine ⟨?_, fun hNotAllowed => absurd ⟨parsed, hParseHttp, hMember⟩ hNotAllowed⟩
          intro parsedOther hAllowed
          have hSame : parsedOther = parsed := by
            have hOtherParse := hAllowed.1
            rw [hParseHttp] at hOtherParse
            exact (Option.some.inj hOtherParse).symm
          rw [hSame]
      · simp only [hMember, decide_false]
        wp_pures
        wp_apply HostHeaderValidationResult.false.wp_alloc $$ [] with %location ⟨Hid, Hok, HerrorCode, Hmessage, HhostHeader, Hresultname⟩
        · itrivial
        wp_pures
        wp_store
        wp_store
        wp_load
        wp_pures
        wp_store
        wp_store
        wp_load
        wp_store
        wp_pures
        have hCells := HostHeaderValidationResult.false.toPermCells (GF := GF) permission
          (l := location) (hostHeader := some header) (hostname := some parsed.hostname)
          (errorCode := [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x5F, 0x68, 0x6F, 0x73, 0x74])
          (message := [0x49, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x48, 0x6F, 0x73, 0x74, 0x3A, 0x20] ++ parsed.hostname)
        simp only [optionVal] at hCells
        imod hCells $$ Hid Hok HerrorCode [] Hmessage HhostHeader Hresultname with Hresult
        · ipureintro
          simp
        imodintro
        iapply Hpost
        ileft
        iexists _, _
        isplitr
        · ipureintro
          rfl
        · iframe Harray Hresult
          ipureintro
          have hParseHttp : urlBoundary.parse (utf16 "http://" ++ header) = some parsed := hParse
          refine ⟨fun hAbsentHeader => absurd hAbsentHeader hAbsent, ?_⟩
          intro headerCopy hHeaderEq _
          have hCopy : headerCopy = header := by simpa using hHeaderEq.symm
          subst hCopy
          refine ⟨?_, fun _ => ⟨_, _, _, _, rfl, Or.inr rfl⟩⟩
          intro parsedOther hAllowed
          have hSame : parsedOther = parsed := by
            have hOtherParse := hAllowed.1
            rw [hParseHttp] at hOtherParse
            exact (Option.some.inj hOtherParse).symm
          exact absurd (hSame ▸ hAllowed.2) hMember
    · wp_pures
      iapply wp_catch_post_throw
      imodintro
      wp_pures
      wp_apply HostHeaderValidationResult.false.wp_alloc $$ [] with %location ⟨Hid, Hok, HerrorCode, Hmessage, HhostHeader, Hresultname⟩
      · itrivial
      wp_pures
      wp_store
      wp_store
      wp_store
      wp_store
      wp_store
      wp_pures
      have hCells := HostHeaderValidationResult.false.toPermCells (GF := GF) permission
        (l := location) (hostHeader := some header) (hostname := none)
        (errorCode := [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x5F, 0x68, 0x6F, 0x73, 0x74, 0x5F, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72])
        (message := [0x49, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x48, 0x6F, 0x73, 0x74, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x3A, 0x20] ++ header)
      simp only [optionVal] at hCells
      imod hCells $$ Hid Hok HerrorCode [] Hmessage HhostHeader Hresultname with Hresult
      · ipureintro
        simp
      imodintro
      iapply Hpost
      ileft
      iexists _, _
      isplitr
      · ipureintro
        rfl
      · iframe Harray Hresult
        ipureintro
        have hParseHttp : urlBoundary.parse (utf16 "http://" ++ header) = none := hThrows
        refine ⟨fun hAbsentHeader => absurd hAbsentHeader hAbsent, ?_⟩
        intro headerCopy hHeaderEq _
        have hCopy : headerCopy = header := by simpa using hHeaderEq.symm
        subst hCopy
        refine ⟨?_, fun _ => ⟨_, _, _, _, rfl, Or.inl rfl⟩⟩
        intro parsedOther hAllowed
        have hOtherParse := hAllowed.1
        rw [hParseHttp] at hOtherParse
        exact absurd hOtherParse (by simp)


theorem validateHostHeader.wp_proof (_h_hostname : URL.hostname.spec (GF := GF))
    (_h_new : URL.new.spec (GF := GF)) :
    validateHostHeader.spec (GF := GF) :=
  validateHostHeader.wp_core

end

end McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
