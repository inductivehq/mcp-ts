import McpServerMiddleware.Specgen
import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Models.OptionCells

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript
open McpServerMiddleware McpServerMiddleware.src.server.middleware.hostHeaderValidation

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF] [Impls]
local bi (IProp GF)

theorem hostHeaderPresentSpec (permission : Perm) (parser : Models.UrlParserModel)
    (hNew : URL.new.triple (GF := GF)
      (Models.urlNewRequires parser) (Models.urlNewEnsures parser) (Models.urlNewThrows parser))
    (hHostname : URL.hostname.triple (GF := GF)
      (Models.urlHostnameRequires parser) (Models.urlHostnameEnsures parser)) :
    validateHostHeader.triple (GF := GF) permission
      (fun pre => ∃ header, pre.hostHeader = some (some header) ∧ header ≠ [])
      (fun post => ∀ header, post.old.hostHeader = some (some header) → header ≠ [] →
        (parser.parse (Models.httpUrlPrefix ++ header) = none →
          ∃ message hostHeader hostname,
            post.ret = HostHeaderValidationResult.Model.false
              (Models.toUtf16 "invalid_host_header") message hostHeader hostname) ∧
        ∀ parts, parser.parse (Models.httpUrlPrefix ++ header) = some parts →
          (parts.hostname ∈ post.old.allowedHostnames →
            post.ret = HostHeaderValidationResult.Model.true parts.hostname) ∧
          (parts.hostname ∉ post.old.allowedHostnames →
            ∃ message hostHeader hostname,
              post.ret = HostHeaderValidationResult.Model.false
                (Models.toUtf16 "invalid_host") message hostHeader hostname))
      (fun _ => True) := by
  intro hostHeader allowedHostnames allowedHostnames₀
  iintro %post ⟨HallowedHostnames, %hRequires⟩ Hpost
  obtain ⟨header, rfl, hNonEmpty⟩ := hRequires
  wp_rec
  wp_pures
  simp only [optionVal_some]
  have hNotEmpty : decide (header = []) = false := by simp [hNonEmpty]
  simp only [hNotEmpty]
  wp_pures
  wp_alloc hostnameCell with HhostnameCell
  wp_pures
  wp_bind (&tryCatch _)
  iapply wp_tryCatch
  wp_pures
  wp_apply (hNew _ _ Unknown.undefined) $$ [] with %urlResult
    (⟨%urlValue, %rfl, Hbase, %hEnsures⟩ | ⟨%thrown, %rfl, Hbase, %hThrows⟩)
  · isplit
    · unfold unknownAt
      ipureintro
      rfl
    · ipureintro
      rfl
  · obtain ⟨parts, hParse, rfl⟩ := hEnsures
    obtain ⟨urlLocation, hLocation⟩ := parser.urlOfIsReference parts
    rw [hLocation]
    wp_pures
    wp_apply wp_checkReference_loc $$ []
    · itrivial
    iintro _
    wp_pures
    wp_apply (hHostname (il_val(#(.loc urlLocation)))) $$ [] with %hostnameText %hHostnameText
    · ipureintro
      exact ⟨parts, hLocation.symm⟩
    wp_pures
    wp_store
    imodintro
    unfold catchPostcondition
    ileft
    isplit
    · ipureintro
      left
      rfl
    have hHostnameEq := hHostnameText parts hLocation.symm
    subst hHostnameEq
    have hParse' : parser.parse (Models.httpUrlPrefix ++ header) = some parts := hParse
    have key : ∀ retM : HostHeaderValidationResult.Model,
        (parts.hostname ∈ allowedHostnames₀ → retM = .true parts.hostname) →
        (parts.hostname ∉ allowedHostnames₀ → ∃ message hostHeader hostname,
          retM = .false (Models.toUtf16 "invalid_host") message hostHeader hostname) →
        ∀ header₁, some (some header) = some (some header₁) → header₁ ≠ [] →
          (parser.parse (Models.httpUrlPrefix ++ header₁) = none → ∃ message hostHeader hostname,
            retM = .false (Models.toUtf16 "invalid_host_header") message hostHeader hostname) ∧
          ∀ parts', parser.parse (Models.httpUrlPrefix ++ header₁) = some parts' →
            (parts'.hostname ∈ allowedHostnames₀ → retM = .true parts'.hostname) ∧
            (parts'.hostname ∉ allowedHostnames₀ → ∃ message hostHeader hostname,
              retM = .false (Models.toUtf16 "invalid_host") message hostHeader hostname) := by
      intro retM hIn hOut header₁ hEq _
      have hSame : header = header₁ := by simpa using hEq
      subst hSame
      refine ⟨fun hNone => ?_, fun parts' hParts' => ?_⟩
      · rw [hParse'] at hNone
        cases hNone
      · rw [hParse'] at hParts'
        cases hParts'
        exact ⟨hIn, hOut⟩
    wp_pures
    wp_apply wp_checkReference_loc $$ []
    · itrivial
    iintro _
    wp_pures
    wp_load
    wp_pures
    wp_apply (wp_arrayIncludes (elementOwn := strElem) parts.hostname) $$ HallowedHostnames
      with HallowedHostnames
    wp_pures
    by_cases hMember : parts.hostname ∈ allowedHostnames₀
    · simp only [hMember, _root_.decide_true]
      wp_pures
      wp_if_false
      wp_pures
      wp_apply HostHeaderValidationResult.true.wp_alloc $$ [] with %object ⟨HobjectId, Hok, HobjectHostname⟩
      · itrivial
      wp_pures
      wp_store
      wp_pures
      wp_load
      wp_store
      wp_pures
      imod HostHeaderValidationResult.true.toPermCells permission $$ HobjectId Hok HobjectHostname
        with Hresult
      imodintro
      iapply Hpost
      ileft
      iexists _
      iexists (HostHeaderValidationResult.Model.true parts.hostname)
      iframe
      ipureintro
      exact ⟨rfl, key _ (fun _ => rfl) (fun hNotMember => absurd hMember hNotMember)⟩
    · simp only [hMember, _root_.decide_false]
      wp_pures
      wp_if_true
      wp_pures
      wp_apply HostHeaderValidationResult.false.wp_alloc $$ [] with %object
        ⟨HobjectId, Hok, HerrorCode, Hmessage, HhostHeader, Hhostname⟩
      · itrivial
      wp_pures
      wp_store
      wp_pures
      wp_store
      wp_pures
      wp_load
      wp_store
      wp_pures
      wp_store
      wp_pures
      wp_load
      wp_store
      wp_pures
      ihave HhostHeader' := Models.cell_string_toSome _ _ header $$ HhostHeader
      ihave Hhostname' := Models.cell_string_toSome _ _ parts.hostname $$ Hhostname
      imod HostHeaderValidationResult.false.toPermCells permission $$ HobjectId Hok HerrorCode
        %(Or.inr (Or.inr rfl)) Hmessage HhostHeader' Hhostname' with Hresult
      imodintro
      iapply Hpost
      ileft
      iexists il_val(#(.loc object))
      iexists (HostHeaderValidationResult.Model.false
        [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x5F, 0x68, 0x6F, 0x73, 0x74]
        ([73, 110, 118, 97, 108, 105, 100, 32, 72, 111, 115, 116, 58, 32] ++ parts.hostname)
        (some header) (some parts.hostname))
      iframe
      ipureintro
      exact ⟨rfl, key _ (fun hMember' => absurd hMember' hMember) (fun _ => ⟨_, _, _, rfl⟩)⟩
  · have hThrows' : parser.parse (Models.httpUrlPrefix ++ header) = none := hThrows
    wp_pures
    imodintro
    unfold catchPostcondition
    iright
    iexists thrown
    isplit
    · ipureintro
      rfl
    wp_pures
    wp_apply HostHeaderValidationResult.false.wp_alloc $$ [] with %object
      ⟨HobjectId, Hok, HerrorCode, Hmessage, HhostHeader, Hhostname⟩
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
    ihave HhostHeader' := Models.cell_string_toSome _ _ header $$ HhostHeader
    ihave Hhostname' := Models.cell_undefined_toNone _ _ $$ Hhostname
    imod HostHeaderValidationResult.false.toPermCells permission $$ HobjectId Hok HerrorCode
      %(Or.inr (Or.inl rfl)) Hmessage HhostHeader' Hhostname' with Hresult
    imodintro
    iapply Hpost
    ileft
    iexists il_val(#(.loc object))
    iexists (HostHeaderValidationResult.Model.false
      [0x69, 0x6E, 0x76, 0x61, 0x6C, 0x69, 0x64, 0x5F, 0x68, 0x6F, 0x73, 0x74, 0x5F, 0x68, 0x65,
        0x61, 0x64, 0x65, 0x72]
      ([73, 110, 118, 97, 108, 105, 100, 32, 72, 111, 115, 116, 32, 104, 101, 97, 100, 101, 114, 58, 32] ++ header)
      (some header) none)
    iframe
    ipureintro
    refine ⟨rfl, fun header₁ hEq _ => ?_⟩
    have hSame : header = header₁ := by simpa using hEq
    subst hSame
    refine ⟨fun _ => ⟨_, _, _, rfl⟩, fun parts' hParts' => ?_⟩
    rw [hThrows'] at hParts'
    cases hParts'
end
theorem McpServerMiddleware.«a Host header is accepted only when its parsed hostname is allowlisted» :
    McpServerMiddleware.Specgen.«a Host header is accepted only when its parsed hostname is allowlisted» := by
  intro hlc GF _ _ permission parser hNew hHostname
  have hPresent := hostHeaderPresentSpec permission parser hNew hHostname
  constructor
  · intro hostHeader allowedHostnames allowedHostnames₀
    iintro %post ⟨HallowedHostnames, %hRequires⟩ Hpost
    obtain ⟨header, hHeader, hNonEmpty⟩ := hRequires
    iapply hPresent hostHeader allowedHostnames allowedHostnames₀ $$ [HallowedHostnames]
    · iframe
      ipureintro
      exact ⟨header, hHeader, hNonEmpty⟩
    iintro %result
    imodintro
    iintro Hresult
    iapply Hpost
    icases Hresult with (⟨%returned, %retModel, %hResult, Harray, Hown, %hEnsures⟩ | ⟨%thrown, %hResult, Harray, -⟩)
    · ileft
      iexists returned
      iexists retModel
      iframe
      ipureintro
      refine ⟨hResult, fun header₁ hEq parts hParts => ?_⟩
      rw [hHeader] at hEq
      have hSame : header = header₁ := by simpa using hEq
      subst hSame
      exact (hEnsures header hHeader hNonEmpty).2 parts hParts
    · iright
      iexists thrown
      iframe
      ipureintro
      exact hResult
  · intro hostHeader allowedHostnames allowedHostnames₀
    iintro %post ⟨HallowedHostnames, %hRequires⟩ Hpost
    obtain ⟨header, hHeader, hNonEmpty, hParse⟩ := hRequires
    iapply hPresent hostHeader allowedHostnames allowedHostnames₀ $$ [HallowedHostnames]
    · iframe
      ipureintro
      exact ⟨header, hHeader, hNonEmpty⟩
    iintro %result
    imodintro
    iintro Hresult
    iapply Hpost
    icases Hresult with (⟨%returned, %retModel, %hResult, Harray, Hown, %hEnsures⟩ | ⟨%thrown, %hResult, Harray, -⟩)
    · ileft
      iexists returned
      iexists retModel
      iframe
      ipureintro
      exact ⟨hResult, (hEnsures header hHeader hNonEmpty).1 hParse⟩
    · iright
      iexists thrown
      iframe
      ipureintro
      exact hResult
