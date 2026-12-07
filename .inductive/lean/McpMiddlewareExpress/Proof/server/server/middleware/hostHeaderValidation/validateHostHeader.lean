import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.hostHeaderValidation.validateHostHeader
import McpMiddlewareExpress.Triple.URL.Triples.Defs
import McpMiddlewareExpress.Spec.URL.hostname
import McpMiddlewareExpress.Spec.URL.new

namespace McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option hygiene false in
/-- Emits the `invalid_host_header` error result from a catch branch in `validateHostHeader`. -/
local macro "host_invalid_header_leaf" : tactic => `(tactic| (
    wp_pures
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
    · iframe Harray Hresult))

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
theorem validateHostHeader.wp_proof (h_hostname : URL.hostname.spec (GF := GF))
    (h_new : URL.new.spec (GF := GF)) :
    validateHostHeader.spec (GF := GF) := by
  intro permission hostHeader allowedHostnames allowedHostnames₀
  iintro %post ⟨Harray, -⟩ Hpost
  wp_rec
  by_cases hAbsent : hostHeader = none ∨ hostHeader = some none ∨ hostHeader = some (some [])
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
    wp_apply (h_new ([0x68, 0x74, 0x74, 0x70, 0x3A, 0x2F, 0x2F] ++ header) il_val(undefined) Unknown.undefined) $$ [] with %outcome Houtcome
    · isplit
      · unfold unknownAt
        ipureintro
        rfl
      · ipureintro
        trivial
    icases Houtcome with (⟨%parsedValue, %rfl, -, -⟩ | ⟨%thrown, %rfl, -, -⟩)
    · wp_pures
      wp_apply (wp_checkReference_native parsedValue (some "hostname") "get") $$ [] with %refOutcome HrefOutcome
      · itrivial
      icases HrefOutcome with (%hOk | ⟨%typeError, %hNullOrUndef⟩)
      · obtain ⟨hNotNull, hNotUndefined, hRefEq⟩ := hOk
        subst hRefEq
        wp_pures
        wp_apply (h_hostname parsedValue) $$ [] with %hostnameUnits -
        · ipureintro
          trivial
        wp_pures
        wp_store
        iapply wp_catch_post_execute
        imodintro
        wp_pures
        wp_apply wp_checkReference_loc $$ [] with -
        · itrivial
        wp_pures
        wp_load
        wp_pures
        wp_apply (wp_arrayIncludes (κ := List UInt16) (location := allowedHostnames) (fraction := permission.dfrac) (elementOwn := strElem) (models := allowedHostnames₀) hostnameUnits) $$ [Harray] with Harray
        · iexact Harray
        by_cases hMember : hostnameUnits ∈ allowedHostnames₀
        · simp only [hMember, _root_.decide_true]
          wp_pures
          wp_apply HostHeaderValidationResult.true.wp_alloc $$ [] with %location ⟨Hid, Hok, Hresultname⟩
          · itrivial
          wp_pures
          wp_store
          wp_load
          wp_store
          wp_pures
          imod HostHeaderValidationResult.true.toPermCells permission (hostname := hostnameUnits) $$ Hid Hok Hresultname with Hresult
          imodintro
          iapply Hpost
          ileft
          iexists _, _
          isplitr
          · ipureintro
            rfl
          · iframe Harray Hresult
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
            (l := location) (hostHeader := some header) (hostname := some hostnameUnits)
            (errorCode := [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x5F, 0x68, 0x6F, 0x73, 0x74])
            (message := [0x49, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x48, 0x6F, 0x73, 0x74, 0x3A, 0x20] ++ hostnameUnits)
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
      · obtain ⟨_, hRefEq⟩ := hNullOrUndef
        subst hRefEq
        host_invalid_header_leaf
    · host_invalid_header_leaf

end

end McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
