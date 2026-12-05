import McpServerMiddleware.Specgen
import McpServerMiddleware.TypeLemmas
import McpServerMiddleware.Models.OptionCells

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript
open McpServerMiddleware McpServerMiddleware.src.server.middleware.originValidation

theorem McpServerMiddleware.«an Origin is accepted only by hostname or by a non-HTTP scheme wildcard» :
    McpServerMiddleware.Specgen.«an Origin is accepted only by hostname or by a non-HTTP scheme wildcard» := by
  intro hlc GF _ _ permission parser hNew hHostname hProtocol originHeader allowedOriginHostnames allowedOriginHostnames₀
  iintro %post ⟨HallowedOrigins, %hRequires⟩ Hpost
  obtain ⟨header, parts, rfl, hNonEmpty, hParse, hHostNonEmpty⟩ := hRequires
  have key : ∀ retM : OriginValidationResult.Model,
      (Models.originAllowed allowedOriginHostnames₀ parts →
        retM = .true (some header) (some parts.hostname)) →
      (¬ Models.originAllowed allowedOriginHostnames₀ parts → ∃ message originHeader hostname,
        retM = .false (Models.toUtf16 "invalid_origin") message originHeader hostname) →
      ∀ header₁ parts₁, some (some header) = some (some header₁) →
        parser.parse header₁ = some parts₁ → parts₁.hostname ≠ [] →
        (Models.originAllowed allowedOriginHostnames₀ parts₁ →
          retM = .true (some header₁) (some parts₁.hostname)) ∧
        (¬ Models.originAllowed allowedOriginHostnames₀ parts₁ → ∃ message originHeader hostname,
          retM = .false (Models.toUtf16 "invalid_origin") message originHeader hostname) := by
    intro retM hAllowed hDenied header₁ parts₁ hEq hParse₁ _
    have hSame : header = header₁ := by simpa using hEq
    subst hSame
    rw [hParse] at hParse₁
    cases hParse₁
    exact ⟨hAllowed, hDenied⟩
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
  · obtain ⟨parts, hParse', rfl⟩ := hEnsures
    rw [hParse] at hParse'
    cases hParse'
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
    have hSchemeValue := hProtocolEnsures parts hLocation.symm
    subst hSchemeValue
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
    have hNotEmpty : decide (parts.hostname = []) = false := by simp [hHostNonEmpty]
    simp only [hNotEmpty]
    wp_pures
    wp_load
    wp_pures
    by_cases hHttp : parts.scheme = [104, 116, 116, 112, 58]
    · simp only [hHttp, _root_.decide_true]
      wp_pures
      wp_if_false
      have hNoWildcard : parts.scheme ≠ Models.toUtf16 "http:" → parts.scheme ≠ Models.toUtf16 "https:" →
          (parts.scheme ++ Models.toUtf16 "//*") ∈ allowedOriginHostnames₀ → False :=
        fun hNotHttp _ _ => hNotHttp (by rw [hHttp]; rfl)
      wp_pures
      wp_apply wp_checkReference_loc $$ []
      · itrivial
      iintro _
      wp_pures
      wp_load
      wp_pures
      wp_apply (wp_arrayIncludes (elementOwn := strElem) parts.hostname) $$ HallowedOrigins
        with HallowedOrigins
      wp_pures
      by_cases hMember : parts.hostname ∈ allowedOriginHostnames₀
      · have hAllowedProp : Models.originAllowed allowedOriginHostnames₀ parts := Or.inl hMember
        simp only [hMember, _root_.decide_true]
        wp_pures
        wp_pures
        wp_apply OriginValidationResult.true.wp_alloc $$ [] with %object ⟨HobjectId, Hok, Horigin, Hhostname⟩
        · itrivial
        wp_pures
        wp_store
        wp_pures
        wp_store
        wp_pures
        wp_load
        wp_store
        wp_pures
        ihave Horigin' := Models.cell_string_toSome _ _ header $$ Horigin
        ihave Hhostname' := Models.cell_string_toSome _ _ parts.hostname $$ Hhostname
        imod OriginValidationResult.true.toPermCells permission $$ HobjectId Hok Horigin' Hhostname' with Hresult
        imodintro
        iapply Hpost
        ileft
        iexists il_val(#(.loc object))
        iexists (OriginValidationResult.Model.true (some header) (some parts.hostname))
        iframe
        ipureintro
        exact ⟨rfl, key _ (fun _ => rfl) (fun hNot => absurd hAllowedProp hNot)⟩
      · simp only [hMember, _root_.decide_false]
        have hNotAllowedProp : ¬ Models.originAllowed allowedOriginHostnames₀ parts := by
          intro hAllowed
          rcases hAllowed with hAllowed | ⟨hHttpNot, hHttpsNot, hWildcardIn⟩
          · exact hMember hAllowed
          · exact hNoWildcard hHttpNot hHttpsNot hWildcardIn
        wp_pures
        wp_pures
        wp_apply OriginValidationResult.false.wp_alloc $$ [] with %object
          ⟨HobjectId, Hok, HerrorCode, Hmessage, HoriginHeader, Hhostname⟩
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
        ihave HoriginHeader' := Models.cell_string_toSome _ _ header $$ HoriginHeader
        ihave Hhostname' := Models.cell_string_toSome _ _ parts.hostname $$ Hhostname
        imod OriginValidationResult.false.toPermCells permission $$ HobjectId Hok HerrorCode
          %(Or.inr rfl) Hmessage HoriginHeader' Hhostname' with Hresult
        imodintro
        iapply Hpost
        ileft
        iexists il_val(#(.loc object))
        iexists (OriginValidationResult.Model.false
          [105, 110, 118, 97, 108, 105, 100, 95, 111, 114, 105, 103, 105, 110]
          ([73, 110, 118, 97, 108, 105, 100, 32, 79, 114, 105, 103, 105, 110, 58, 32] ++ parts.hostname) (some header) (some parts.hostname))
        iframe
        ipureintro
        exact ⟨rfl, key _ (fun hAllowed => absurd hAllowed hNotAllowedProp) (fun _ => ⟨_, _, _, rfl⟩)⟩
    · simp only [hHttp, _root_.decide_false]
      wp_pures
      wp_load
      wp_pures
      by_cases hHttps : parts.scheme = [104, 116, 116, 112, 115, 58]
      · simp only [hHttps, _root_.decide_true]
        wp_pures
        have hNoWildcard : parts.scheme ≠ Models.toUtf16 "http:" → parts.scheme ≠ Models.toUtf16 "https:" →
            (parts.scheme ++ Models.toUtf16 "//*") ∈ allowedOriginHostnames₀ → False :=
          fun _ hNotHttps _ => hNotHttps (by rw [hHttps]; rfl)
        wp_pures
        wp_apply wp_checkReference_loc $$ []
        · itrivial
        iintro _
        wp_pures
        wp_load
        wp_pures
        wp_apply (wp_arrayIncludes (elementOwn := strElem) parts.hostname) $$ HallowedOrigins
          with HallowedOrigins
        wp_pures
        by_cases hMember : parts.hostname ∈ allowedOriginHostnames₀
        · have hAllowedProp : Models.originAllowed allowedOriginHostnames₀ parts := Or.inl hMember
          simp only [hMember, _root_.decide_true]
          wp_pures
          wp_pures
          wp_apply OriginValidationResult.true.wp_alloc $$ [] with %object ⟨HobjectId, Hok, Horigin, Hhostname⟩
          · itrivial
          wp_pures
          wp_store
          wp_pures
          wp_store
          wp_pures
          wp_load
          wp_store
          wp_pures
          ihave Horigin' := Models.cell_string_toSome _ _ header $$ Horigin
          ihave Hhostname' := Models.cell_string_toSome _ _ parts.hostname $$ Hhostname
          imod OriginValidationResult.true.toPermCells permission $$ HobjectId Hok Horigin' Hhostname' with Hresult
          imodintro
          iapply Hpost
          ileft
          iexists il_val(#(.loc object))
          iexists (OriginValidationResult.Model.true (some header) (some parts.hostname))
          iframe
          ipureintro
          exact ⟨rfl, key _ (fun _ => rfl) (fun hNot => absurd hAllowedProp hNot)⟩
        · simp only [hMember, _root_.decide_false]
          have hNotAllowedProp : ¬ Models.originAllowed allowedOriginHostnames₀ parts := by
            intro hAllowed
            rcases hAllowed with hAllowed | ⟨hHttpNot, hHttpsNot, hWildcardIn⟩
            · exact hMember hAllowed
            · exact hNoWildcard hHttpNot hHttpsNot hWildcardIn
          wp_pures
          wp_pures
          wp_apply OriginValidationResult.false.wp_alloc $$ [] with %object
            ⟨HobjectId, Hok, HerrorCode, Hmessage, HoriginHeader, Hhostname⟩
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
          ihave HoriginHeader' := Models.cell_string_toSome _ _ header $$ HoriginHeader
          ihave Hhostname' := Models.cell_string_toSome _ _ parts.hostname $$ Hhostname
          imod OriginValidationResult.false.toPermCells permission $$ HobjectId Hok HerrorCode
            %(Or.inr rfl) Hmessage HoriginHeader' Hhostname' with Hresult
          imodintro
          iapply Hpost
          ileft
          iexists il_val(#(.loc object))
          iexists (OriginValidationResult.Model.false
            [105, 110, 118, 97, 108, 105, 100, 95, 111, 114, 105, 103, 105, 110]
            ([73, 110, 118, 97, 108, 105, 100, 32, 79, 114, 105, 103, 105, 110, 58, 32] ++ parts.hostname) (some header) (some parts.hostname))
          iframe
          ipureintro
          exact ⟨rfl, key _ (fun hAllowed => absurd hAllowed hNotAllowedProp) (fun _ => ⟨_, _, _, rfl⟩)⟩
      · simp only [hHttps, _root_.decide_false]
        wp_pures
        wp_if_true
        wp_pures
        wp_apply wp_checkReference_loc $$ []
        · itrivial
        iintro _
        wp_pures
        wp_load
        wp_pures
        wp_apply (wp_arrayIncludes (elementOwn := strElem) (parts.scheme ++ [47, 47, 42])) $$ HallowedOrigins
          with HallowedOrigins
        wp_pures
        by_cases hWildcard : (parts.scheme ++ [47, 47, 42]) ∈ allowedOriginHostnames₀
        · have hAllowedProp : Models.originAllowed allowedOriginHostnames₀ parts :=
            Or.inr ⟨fun hEq => hHttp (by rw [hEq]; rfl), fun hEq => hHttps (by rw [hEq]; rfl), hWildcard⟩
          simp only [hWildcard, _root_.decide_true]
          wp_pures
          wp_pures
          wp_apply OriginValidationResult.true.wp_alloc $$ [] with %object ⟨HobjectId, Hok, Horigin, Hhostname⟩
          · itrivial
          wp_pures
          wp_store
          wp_pures
          wp_store
          wp_pures
          wp_load
          wp_store
          wp_pures
          ihave Horigin' := Models.cell_string_toSome _ _ header $$ Horigin
          ihave Hhostname' := Models.cell_string_toSome _ _ parts.hostname $$ Hhostname
          imod OriginValidationResult.true.toPermCells permission $$ HobjectId Hok Horigin' Hhostname' with Hresult
          imodintro
          iapply Hpost
          ileft
          iexists _
          iexists (OriginValidationResult.Model.true (some header) (some parts.hostname))
          iframe
          ipureintro
          exact ⟨rfl, key _ (fun _ => rfl) (fun hNot => absurd hAllowedProp hNot)⟩
        · simp only [hWildcard, _root_.decide_false]
          wp_pures
          have hNoWildcard : parts.scheme ≠ Models.toUtf16 "http:" → parts.scheme ≠ Models.toUtf16 "https:" →
              (parts.scheme ++ Models.toUtf16 "//*") ∈ allowedOriginHostnames₀ → False :=
            fun _ _ hIn => hWildcard hIn
          wp_pures
          wp_apply wp_checkReference_loc $$ []
          · itrivial
          iintro _
          wp_pures
          wp_load
          wp_pures
          wp_apply (wp_arrayIncludes (elementOwn := strElem) parts.hostname) $$ HallowedOrigins
            with HallowedOrigins
          wp_pures
          by_cases hMember : parts.hostname ∈ allowedOriginHostnames₀
          · have hAllowedProp : Models.originAllowed allowedOriginHostnames₀ parts := Or.inl hMember
            simp only [hMember, _root_.decide_true]
            wp_pures
            wp_pures
            wp_apply OriginValidationResult.true.wp_alloc $$ [] with %object ⟨HobjectId, Hok, Horigin, Hhostname⟩
            · itrivial
            wp_pures
            wp_store
            wp_pures
            wp_store
            wp_pures
            wp_load
            wp_store
            wp_pures
            ihave Horigin' := Models.cell_string_toSome _ _ header $$ Horigin
            ihave Hhostname' := Models.cell_string_toSome _ _ parts.hostname $$ Hhostname
            imod OriginValidationResult.true.toPermCells permission $$ HobjectId Hok Horigin' Hhostname' with Hresult
            imodintro
            iapply Hpost
            ileft
            iexists il_val(#(.loc object))
            iexists (OriginValidationResult.Model.true (some header) (some parts.hostname))
            iframe
            ipureintro
            exact ⟨rfl, key _ (fun _ => rfl) (fun hNot => absurd hAllowedProp hNot)⟩
          · simp only [hMember, _root_.decide_false]
            have hNotAllowedProp : ¬ Models.originAllowed allowedOriginHostnames₀ parts := by
              intro hAllowed
              rcases hAllowed with hAllowed | ⟨hHttpNot, hHttpsNot, hWildcardIn⟩
              · exact hMember hAllowed
              · exact hNoWildcard hHttpNot hHttpsNot hWildcardIn
            wp_pures
            wp_pures
            wp_apply OriginValidationResult.false.wp_alloc $$ [] with %object
              ⟨HobjectId, Hok, HerrorCode, Hmessage, HoriginHeader, Hhostname⟩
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
            ihave HoriginHeader' := Models.cell_string_toSome _ _ header $$ HoriginHeader
            ihave Hhostname' := Models.cell_string_toSome _ _ parts.hostname $$ Hhostname
            imod OriginValidationResult.false.toPermCells permission $$ HobjectId Hok HerrorCode
              %(Or.inr rfl) Hmessage HoriginHeader' Hhostname' with Hresult
            imodintro
            iapply Hpost
            ileft
            iexists il_val(#(.loc object))
            iexists (OriginValidationResult.Model.false
              [105, 110, 118, 97, 108, 105, 100, 95, 111, 114, 105, 103, 105, 110]
              ([73, 110, 118, 97, 108, 105, 100, 32, 79, 114, 105, 103, 105, 110, 58, 32] ++ parts.hostname) (some header) (some parts.hostname))
            iframe
            ipureintro
            exact ⟨rfl, key _ (fun hAllowed => absurd hAllowed hNotAllowedProp) (fun _ => ⟨_, _, _, rfl⟩)⟩
  · have hThrows' : parser.parse header = none := hThrows
    rw [hParse] at hThrows'
    cases hThrows'
