import McpServerMiddleware.Specgen
import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Models.OptionCells

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript
open McpServerMiddleware McpServerMiddleware.src.server.middleware.originValidation

theorem McpServerMiddleware.«an unparsable or hostless Origin header is rejected with invalid_origin_header» :
    McpServerMiddleware.Specgen.«an unparsable or hostless Origin header is rejected with invalid_origin_header» := by
  intro hlc GF _ _ permission parser hNew hHostname hProtocol originHeader allowedOriginHostnames allowedOriginHostnames₀
  iintro %post ⟨HallowedOrigins, %hRequires⟩ Hpost
  obtain ⟨header, rfl, hNonEmpty, hFailure⟩ := hRequires
  wp_rec
  wp_pures
  rw [decide_eq_false hNonEmpty]
  wp_pures
  wp_alloc hostnameCell with HhostnameCell
  wp_pures
  wp_alloc schemeCell with HschemeCell
  wp_pures
  wp_apply wp_tryCatch
  wp_pures
  wp_apply (hNew header il_val(undefined) Unknown.undefined) $$ [] with %outcome
    (⟨%urlValue, %rfl, -, %hEnsures⟩ | ⟨%thrown, %rfl, -, %hThrows⟩)
  · simp only [unknownAt]
    ipureintro
    simp [Models.urlNewRequires]
  · obtain ⟨parts, hParse, rfl⟩ := hEnsures
    have hHostEmpty : parts.hostname = [] := by
      rcases hFailure with hNone | ⟨other, hOther, hEmpty⟩
      · rw [hNone] at hParse; cases hParse
      · rw [hOther] at hParse; cases hParse; exact hEmpty
    obtain ⟨urlLocation, hLocation⟩ := parser.urlOfIsReference parts
    rw [hLocation]
    wp_pures
    wp_apply wp_checkReference_loc $$ []
    · itrivial
    iintro _
    wp_pures
    wp_apply (hHostname (il_val(#(.loc urlLocation)))) $$ [] with %hostnameValue %hHostnameEnsures
    · ipureintro
      exact ⟨parts, hLocation.symm⟩
    have hHostnameValue := hHostnameEnsures parts hLocation.symm
    subst hHostnameValue
    wp_pures
    wp_store
    wp_pures
    wp_apply wp_checkReference_loc $$ []
    · itrivial
    iintro _
    wp_pures
    wp_apply (hProtocol (il_val(#(.loc urlLocation)))) $$ [] with %schemeValue %hProtocolEnsures
    · ipureintro
      exact ⟨parts, hLocation.symm⟩
    wp_pures
    wp_store
    imodintro
    unfold catchPostcondition
    ileft
    isplitr
    · ipureintro
      exact Or.inl rfl
    wp_pures
    wp_load
    wp_pures
    rw [hHostEmpty]
    wp_pures
    wp_pures
    wp_pures
    wp_apply OriginValidationResult.false.wp_alloc $$ [] with %object ⟨HobjectId, Hok, HerrorCode, Hmessage, HoriginHeader, Hhostname⟩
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
    ihave Hhostname' := Models.cell_undefined_toNone _ _ $$ Hhostname
    ihave HoriginHeader' := Models.cell_string_toSome _ _ _ $$ HoriginHeader
    imod OriginValidationResult.false.toPermCells permission $$ HobjectId Hok HerrorCode %(Or.inl rfl) Hmessage HoriginHeader' Hhostname' with Hresult
    imodintro
    iapply Hpost
    ileft
    iexists _
    iexists _
    iframe
    ipureintro
    exact ⟨rfl, _, _, _, rfl⟩
  · wp_pures
    imodintro
    unfold catchPostcondition
    iright
    iexists thrown
    isplitr
    · ipureintro
      rfl
    wp_pures
    wp_apply OriginValidationResult.false.wp_alloc $$ [] with %object ⟨HobjectId, Hok, HerrorCode, Hmessage, HoriginHeader, Hhostname⟩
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
    ihave Hhostname' := Models.cell_undefined_toNone _ _ $$ Hhostname
    ihave HoriginHeader' := Models.cell_string_toSome _ _ _ $$ HoriginHeader
    imod OriginValidationResult.false.toPermCells permission $$ HobjectId Hok HerrorCode %(Or.inl rfl) Hmessage HoriginHeader' Hhostname' with Hresult
    imodintro
    iapply Hpost
    ileft
    iexists _
    iexists _
    iframe
    ipureintro
    exact ⟨rfl, _, _, _, rfl⟩
