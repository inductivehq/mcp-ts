import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.originValidation.validateOriginHeader
import McpMiddlewareExpress.Triple.URL.Triples.Defs
import McpMiddlewareExpress.Spec.URL.new
import McpMiddlewareExpress.Spec.URL.hostname
import McpMiddlewareExpress.Spec.URL.protocol

namespace McpMiddlewareExpress.server.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option hygiene false in
/-- Emits the `invalid_origin_header` error result from a catch branch. -/
local macro "origin_invalid_header_catch_leaf" : tactic => `(tactic| (
    wp_pures
    iapply wp_catch_post_throw
    imodintro
    wp_pures
    wp_apply OriginValidationResult.false.wp_alloc $$ [] with %l ⟨Hid, Hok, Hcode, Hmessage, Horigin, Hhostname⟩
    · itrivial
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    have hCells := OriginValidationResult.false.toPermCells (GF := GF) permission (l := l)
      (errorCode := [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x5F, 0x6F, 0x72, 0x69, 0x67, 0x69, 0x6E, 0x5F, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72])
      (message := [0x49, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x4F, 0x72, 0x69, 0x67, 0x69, 0x6E, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x3A, 0x20] ++ header)
      (originHeader := some header) (hostname := none)
    simp only [optionVal] at hCells
    imod hCells $$ Hid Hok Hcode [] Hmessage Horigin Hhostname with Hobject
    · ipureintro
      trivial
    imodintro
    iapply Hpost
    ileft
    iexists _, _
    isplitr
    · ipureintro
      rfl
    · iframe Harray Hobject))

set_option hygiene false in
/-- Emits the `true` result when a parsed Origin is allowlisted. -/
local macro "origin_true_leaf" : tactic => `(tactic| (
    wp_pures
    wp_apply OriginValidationResult.true.wp_alloc $$ [] with %l ⟨Hid, Hok, Horigin, Hhostname⟩
    · itrivial
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_load
    wp_pures
    wp_store
    wp_pures
    have hCells := OriginValidationResult.true.toPermCells (GF := GF) permission (l := l)
      (origin := some header) (hostname := some hostnameUnits)
    simp only [optionVal] at hCells
    imod hCells $$ Hid Hok Horigin Hhostname with Hobject
    imodintro
    iapply Hpost
    ileft
    iexists _, _
    isplitr
    · ipureintro
      rfl
    · iframe Harray Hobject))

set_option hygiene false in
/-- Emits the `invalid_origin` result when a parsed Origin is not allowlisted. -/
local macro "origin_false_leaf" : tactic => `(tactic| (
    wp_pures
    wp_apply OriginValidationResult.false.wp_alloc $$ [] with %l ⟨Hid, Hok, Hcode, Hmessage, Horigin, Hhostname⟩
    · itrivial
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_load
    wp_pures
    wp_store
    wp_pures
    wp_store
    wp_pures
    wp_load
    wp_pures
    wp_store
    wp_pures
    have hCells := OriginValidationResult.false.toPermCells (GF := GF) permission (l := l)
      (errorCode := [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x5F, 0x6F, 0x72, 0x69, 0x67, 0x69, 0x6E])
      (message := [0x49, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x4F, 0x72, 0x69, 0x67, 0x69, 0x6E, 0x3A, 0x20] ++ hostnameUnits)
      (originHeader := some header) (hostname := some hostnameUnits)
    simp only [optionVal] at hCells
    imod hCells $$ Hid Hok Hcode [] Hmessage Horigin Hhostname with Hobject
    · ipureintro
      trivial
    imodintro
    iapply Hpost
    ileft
    iexists _, _
    isplitr
    · ipureintro
      rfl
    · iframe Harray Hobject))

set_option hygiene false in
/-- Performs the hostname allowlist check once scheme validation did not already allow it. -/
local macro "origin_hostname_check" : tactic => `(tactic| (
    wp_apply wp_checkReference_loc $$ [] with -
    · itrivial
    wp_pures
    wp_load
    wp_pures
    wp_apply (wp_arrayIncludes hostnameUnits (location := allowedOriginHostnames) (fraction := permission.dfrac) (elementOwn := strElem) (models := allowedOriginHostnames₀)) $$ [Harray] with Harray
    · iexact Harray
    wp_pures
    by_cases hMember : hostnameUnits ∈ allowedOriginHostnames₀
    · simp only [hMember, _root_.decide_true, Bool.not_true]
      origin_true_leaf
    · simp only [hMember, decide_false, Bool.not_false]
      origin_false_leaf))

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
theorem validateOriginHeader.wp_proof (h_new : URL.new.spec (GF := GF))
    (h_hostname : URL.hostname.spec (GF := GF)) (h_protocol : URL.protocol.spec (GF := GF)) :
    validateOriginHeader.spec (GF := GF) := by
  intro permission originHeader allowedOriginHostnames allowedOriginHostnames₀
  iintro %post ⟨Harray, -⟩ Hpost
  by_cases hAbsent : originHeader = none ∨ originHeader = some none ∨ originHeader = some (some [])
  · rcases hAbsent with rfl | rfl | rfl <;>
    · wp_rec
      wp_pures
      wp_apply OriginValidationResult.true.wp_alloc $$ [] with %l ⟨Hid, Hok, Horigin, Hhostname⟩
      · itrivial
      wp_pures
      wp_store
      wp_store
      wp_store
      wp_pures
      have hCells := OriginValidationResult.true.toPermCells (GF := GF) (origin := none) (hostname := none) permission (l := l)
      simp only [optionVal] at hCells
      imod hCells $$ Hid Hok Horigin Hhostname with Hobject
      imodintro
      iapply Hpost
      ileft
      iexists _, _
      isplitr
      · ipureintro
        rfl
      · iframe Harray Hobject
  · obtain ⟨header, rfl, hNonempty⟩ : ∃ header, originHeader = some (some header) ∧ header ≠ [] := by
      rcases originHeader with _ | _ | header
      · exact absurd (Or.inl rfl) hAbsent
      · exact absurd (Or.inr (Or.inl rfl)) hAbsent
      · rcases header with _ | header
        · exact absurd (Or.inr (Or.inr rfl)) hAbsent
        · exact ⟨_, rfl, by simp⟩
    have hDecide : decide (header = []) = false := by simp [hNonempty]
    wp_rec
    wp_pures
    rw [hDecide]
    wp_pures
    wp_alloc hostnameCell with HhostnameCell
    wp_alloc schemeCell with HschemeCell
    wp_pures
    wp_apply wp_tryCatch
    wp_pures
    wp_apply (h_new header il_val(undefined) Unknown.undefined) $$ [] with %outcome Houtcome
    · isplit
      · unfold unknownAt
        ipureintro
        rfl
      · ipureintro
        trivial
    icases Houtcome with (⟨%url, %hUrl, -, -⟩ | ⟨%thrown, %hThrown, -, -⟩)
    · subst hUrl
      wp_pures
      wp_apply (wp_checkReference_native url (some "hostname") "get") $$ [] with %refOutcome HrefOutcome
      · itrivial
      icases HrefOutcome with (%hOk | ⟨%typeError, %hNullOrUndef⟩)
      · obtain ⟨hNotNull, hNotUndefined, hRefEq⟩ := hOk
        subst hRefEq
        wp_pures
        wp_apply (h_hostname url) $$ [] with %hostnameUnits -
        · ipureintro
          trivial
        wp_pures
        wp_store
        wp_pures
        wp_apply (wp_checkReference_value url _ hNotNull hNotUndefined) $$ [] with -
        · itrivial
        wp_pures
        wp_apply (h_protocol url) $$ [] with %schemeUnits -
        · ipureintro
          trivial
        wp_pures
        wp_store
        imodintro
        iapply wp_catch_post_execute
        wp_pures
        wp_load
        wp_pures
        by_cases hEmpty : hostnameUnits = []
        · simp only [hEmpty, _root_.decide_true]
          wp_pures
          wp_apply OriginValidationResult.false.wp_alloc $$ [] with %l ⟨Hid, Hok, Hcode, Hmessage, Horigin, Hhostname⟩
          · itrivial
          wp_pures
          wp_store
          wp_store
          wp_store
          wp_store
          wp_store
          wp_pures
          have hCells := OriginValidationResult.false.toPermCells (GF := GF) permission (l := l)
            (errorCode := [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x5F, 0x6F, 0x72, 0x69, 0x67, 0x69, 0x6E, 0x5F, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72])
            (message := [0x49, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x20, 0x4F, 0x72, 0x69, 0x67, 0x69, 0x6E, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x3A, 0x20] ++ header)
            (originHeader := some header) (hostname := none)
          simp only [optionVal] at hCells
          imod hCells $$ Hid Hok Hcode [] Hmessage Horigin Hhostname with Hobject
          · ipureintro
            trivial
          imodintro
          iapply Hpost
          ileft
          iexists _, _
          isplitr
          · ipureintro
            rfl
          · iframe Harray Hobject
        · have hEmptyDecide : decide (hostnameUnits = []) = false := by simp [hEmpty]
          rw [hEmptyDecide]
          wp_pures
          wp_load
          wp_pures
          by_cases hHttp : schemeUnits = [104, 116, 116, 112, 58]
          · simp only [hHttp, _root_.decide_true, Bool.not_true]
            wp_pures
            origin_hostname_check
          · simp only [hHttp, decide_false, Bool.not_false]
            wp_pures
            wp_load
            wp_pures
            by_cases hHttps : schemeUnits = [104, 116, 116, 112, 115, 58]
            · simp only [hHttps, _root_.decide_true, Bool.not_true]
              wp_pures
              origin_hostname_check
            · simp only [hHttps, decide_false, Bool.not_false]
              wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              wp_load
              wp_pures
              wp_apply (wp_arrayIncludes (schemeUnits ++ [0x2F, 0x2F, 0x2A]) (location := allowedOriginHostnames) (fraction := permission.dfrac) (elementOwn := strElem) (models := allowedOriginHostnames₀)) $$ [Harray] with Harray
              · iexact Harray
              wp_pures
              by_cases hSchemeMember : (schemeUnits ++ [0x2F, 0x2F, 0x2A]) ∈ allowedOriginHostnames₀
              · simp only [hSchemeMember, _root_.decide_true, Bool.not_true]
                origin_true_leaf
              · simp only [hSchemeMember, decide_false, Bool.not_false]
                wp_pures
                origin_hostname_check
      · obtain ⟨_, hRefEq⟩ := hNullOrUndef
        subst hRefEq
        origin_invalid_header_catch_leaf
    · subst hThrown
      origin_invalid_header_catch_leaf

end

end McpMiddlewareExpress.server.server.middleware.originValidation
