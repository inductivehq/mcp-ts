import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.originValidation.validateOriginHeader
import McpMiddlewareExpress.Triple.URL.Triples.Defs
import McpMiddlewareExpress.Spec.URL.new
import McpMiddlewareExpress.Spec.URL.hostname
import McpMiddlewareExpress.Spec.URL.protocol

namespace McpMiddlewareExpress.server.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false
section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

omit [Impls] in
theorem validateOriginHeader.ensures_true_absent (urlBoundary : Web.UrlBoundary)
    {originHeader : Option (Option (List UInt16))} (allowedOriginHostnames : List (List UInt16))
    (origin hostname : Option (List UInt16)) (hAbsent : Intent.HeaderAbsent originHeader) :
    validateOriginHeader.ensures urlBoundary
      ⟨⟨originHeader, allowedOriginHostnames⟩, .true origin hostname⟩ := by
  refine ⟨fun _ => ⟨origin, hostname, rfl⟩, ?_, ?_⟩
  · intro header hHeader hNonEmpty
    rcases hAbsent with rfl | rfl | rfl <;> simp_all
  · intro header hHeader hNonEmpty
    rcases hAbsent with rfl | rfl | rfl <;> simp_all

omit [Impls] in
theorem validateOriginHeader.ensures_false_unparseable (urlBoundary : Web.UrlBoundary)
    (header : List UInt16) (hNonEmpty : header ≠ []) (allowedOriginHostnames : List (List UInt16))
    (hBad : urlBoundary.parse header = none ∨
      ∃ parsed, urlBoundary.parse header = some parsed ∧ parsed.hostname = [])
    (message : List UInt16) (originHeaderEcho hostname : Option (List UInt16)) :
    validateOriginHeader.ensures urlBoundary
      ⟨⟨some (some header), allowedOriginHostnames⟩,
        .false (utf16 "invalid_origin_header") message originHeaderEcho hostname⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h | h) <;> simp_all
  · intro header' hHeader _ _
    exact ⟨message, originHeaderEcho, hostname, rfl⟩
  · intro header' hHeader hNonEmpty'
    simp only [Option.some.injEq] at hHeader
    subst hHeader
    constructor
    · rintro parsed ⟨hParse, hHostname, -⟩
      rcases hBad with hNone | ⟨other, hOther, hEmpty⟩
      · simp [hNone] at hParse
      · rw [hOther] at hParse
        cases hParse
        exact absurd hEmpty hHostname
    · rintro parsed hParse hHostname -
      rcases hBad with hNone | ⟨other, hOther, hEmpty⟩
      · simp [hNone] at hParse
      · rw [hOther] at hParse
        cases hParse
        exact absurd hEmpty hHostname

omit [Impls] in
theorem validateOriginHeader.ensures_true_allowed (urlBoundary : Web.UrlBoundary)
    (header : List UInt16) (allowedOriginHostnames : List (List UInt16))
    (parsed : Web.ParsedUrl) (hParse : urlBoundary.parse header = some parsed)
    (hHostname : parsed.hostname ≠ []) (hAllowlisted : Intent.originAllowlisted allowedOriginHostnames parsed) :
    validateOriginHeader.ensures urlBoundary
      ⟨⟨some (some header), allowedOriginHostnames⟩, .true (some header) (some parsed.hostname)⟩ := by
  refine ⟨fun _ => ⟨_, _, rfl⟩, ?_, ?_⟩
  · intro header' hHeader _ hBad
    simp only [Option.some.injEq] at hHeader
    subst hHeader
    rcases hBad with hNone | ⟨other, hOther, hEmpty⟩
    · simp [hNone] at hParse
    · rw [hOther] at hParse
      cases hParse
      exact absurd hEmpty hHostname
  · intro header' hHeader hNonEmpty'
    simp only [Option.some.injEq] at hHeader
    subst hHeader
    constructor
    · intro other _
      exact ⟨_, _, rfl⟩
    · rintro other hOther _ hNot
      rw [hParse] at hOther
      cases hOther
      exact absurd hAllowlisted hNot

omit [Impls] in
theorem validateOriginHeader.ensures_false_not_allowed (urlBoundary : Web.UrlBoundary)
    (header : List UInt16) (hNonEmpty : header ≠ []) (allowedOriginHostnames : List (List UInt16))
    (parsed : Web.ParsedUrl) (hParse : urlBoundary.parse header = some parsed)
    (hHostname : parsed.hostname ≠ [])
    (hNotAllowlisted : ¬ Intent.originAllowlisted allowedOriginHostnames parsed)
    (message : List UInt16) (originHeaderEcho hostname : Option (List UInt16)) :
    validateOriginHeader.ensures urlBoundary
      ⟨⟨some (some header), allowedOriginHostnames⟩,
        .false (utf16 "invalid_origin") message originHeaderEcho hostname⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h | h) <;> simp_all
  · intro header' hHeader _ hBad
    simp only [Option.some.injEq] at hHeader
    subst hHeader
    rcases hBad with hNone | ⟨other, hOther, hEmpty⟩
    · simp [hNone] at hParse
    · rw [hOther] at hParse
      cases hParse
      exact absurd hEmpty hHostname
  · intro header' hHeader hNonEmpty'
    simp only [Option.some.injEq] at hHeader
    subst hHeader
    constructor
    · rintro other ⟨hOther, -, hAllowlisted⟩
      rw [hParse] at hOther
      cases hOther
      exact absurd hAllowlisted hNotAllowlisted
    · intro other _ _ _
      exact ⟨message, originHeaderEcho, hostname, rfl⟩

theorem validateOriginHeader.wp_of_contract : validateOriginHeader.spec (GF := GF) := by
  intro urlBoundary hContract permission originHeader allowedOriginHostnames allowedOriginHostnames₀
  obtain ⟨hNew, hHostname, hProtocol⟩ := hContract
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  by_cases hAbsent : Intent.HeaderAbsent originHeader
  · have hAbsentCases := hAbsent
    rcases hAbsentCases with rfl | rfl | rfl <;>
    (wp_rec
     wp_pures
     wp_apply OriginValidationResult.true.wp_alloc
     · itrivial
     iintro %l ⟨Hid, Hok, Horigin, Hhostname⟩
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
       ipureintro
       exact ensures_true_absent urlBoundary allowedOriginHostnames₀ none none hAbsent)
  · obtain ⟨header, rfl, hNonEmpty⟩ : ∃ header, originHeader = some (some header) ∧ header ≠ [] := by
      rcases originHeader with _ | _ | header
      · exact absurd (Or.inl rfl) hAbsent
      · exact absurd (Or.inr (Or.inl rfl)) hAbsent
      · exact ⟨header, rfl, fun hEmpty => hAbsent (Or.inr (Or.inr (by rw [hEmpty])))⟩
    have hDecide : decide (header = []) = false := by simp [hNonEmpty]
    wp_rec
    wp_pures
    rw [hDecide]
    wp_pures
    wp_alloc hostnameCell with HhostnameCell
    wp_alloc schemeCell with HschemeCell
    wp_pures
    wp_apply wp_tryCatch
    wp_pures
    wp_apply (hNew header il_val(undefined) Unknown.undefined) $$ [] with %outcome Houtcome
    · isplit
      · unfold unknownAt
        ipureintro
        rfl
      · ipureintro
        trivial
    icases Houtcome with (⟨%url, %hUrl, -, %hUrlEnsures⟩ | ⟨%thrown, %hThrown, -, %hThrownEnsures⟩)
    · subst hUrl
      obtain ⟨hNotNull, hNotUndefined, parsed, hParse, hOfVal⟩ := hUrlEnsures
      wp_pures
      wp_apply (wp_checkReference_value url _ hNotNull hNotUndefined) $$ [] with -
      · itrivial
      wp_pures
      wp_apply (hHostname url) $$ [] with %hostnameValue %hHostnameEnsures
      · ipureintro
        simp [Web.UrlBoundary.validUrl, hOfVal]
      wp_pures
      wp_store
      wp_pures
      wp_apply (wp_checkReference_value url _ hNotNull hNotUndefined) $$ [] with -
      · itrivial
      wp_pures
      wp_apply (hProtocol url) $$ [] with %schemeValue %hSchemeEnsures
      · ipureintro
        simp [Web.UrlBoundary.validUrl, hOfVal]
      wp_pures
      wp_store
      imodintro
      iapply wp_catch_post_execute
      wp_pures
      wp_load
      wp_pures
      have hParse' : urlBoundary.parse header = some parsed := hParse
      have hHostnameEq : hostnameValue = parsed.hostname := hHostnameEnsures parsed hOfVal
      have hSchemeEq : schemeValue = parsed.protocol := hSchemeEnsures parsed hOfVal
      subst hHostnameEq hSchemeEq
      by_cases hEmpty : parsed.hostname = []
      · simp only [hEmpty, _root_.decide_true]
        wp_pures
        wp_apply OriginValidationResult.false.wp_alloc
        · itrivial
        iintro %l ⟨Hid, Hok, Hcode, Hmessage, Horigin, Hhostname⟩
        wp_pures
        wp_store
        wp_store
        wp_store
        wp_store
        wp_store
        wp_pures
        have hCells := OriginValidationResult.false.toPermCells (GF := GF) permission (l := l)
          (errorCode := [0x69, 0x6e, 0x76, 0x61, 0x6c, 0x69, 0x64, 0x5f, 0x6f, 0x72, 0x69, 0x67, 0x69, 0x6e, 0x5f, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72])
          (message := [0x49, 0x6e, 0x76, 0x61, 0x6c, 0x69, 0x64, 0x20, 0x4f, 0x72, 0x69, 0x67, 0x69, 0x6e, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x3a, 0x20] ++ header) (originHeader := some header) (hostname := none)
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
          ipureintro
          exact ensures_false_unparseable urlBoundary header hNonEmpty allowedOriginHostnames₀
            (Or.inr ⟨parsed, hParse', hEmpty⟩) _ _ _
      · have hEmptyDecide : decide (parsed.hostname = []) = false := by simp [hEmpty]
        rw [hEmptyDecide]
        wp_pures
        -- Compute `schemeAllowed` without duplicating the remainder of the function.
        wp_bind (if (if ~(!(#(.loc schemeCell)) = utf16("http:")) then
            ~(!(#(.loc schemeCell)) = utf16("https:"))
          else
            #(.bool false)) then
            (let t₁₀ := #(.loc allowedOriginHostnames);
             let r₁₁ := &checkReference t₁₀ &(referenceTypeError (some "includes") "call");
             match r₁₁ with
             | injl(t₁₁) => let t₁₂ := !(#(.loc schemeCell)) ++ utf16("//*");
               injl(&arrayIncludes t₁₁ t₁₂)
             | injr(e) => injr(e))
          else
            injl(#(.bool false)))
        iapply (wp_wand (Φ := fun out => iprop(
            arrayAt allowedOriginHostnames permission.dfrac strElem allowedOriginHostnames₀ ∗
            schemeCell ↦ some il_val(#(.str16 parsed.protocol)) ∗
            ⌜∃ schemeAllowed : Bool, out = il_val(injl(#(.bool schemeAllowed))) ∧
              (schemeAllowed = true ↔
                parsed.protocol ≠ utf16 "http:" ∧ parsed.protocol ≠ utf16 "https:" ∧
                (parsed.protocol ++ utf16 "//*") ∈ allowedOriginHostnames₀)⌝)))
          $$ [Harray HschemeCell]
        · wp_load
          wp_pures
          by_cases hHttp : parsed.protocol = [104, 116, 116, 112, 58]
          · simp only [hHttp, _root_.decide_true, Bool.not_true]
            wp_pures
            (try wp_if_false)
            imodintro
            iframe Harray HschemeCell
            ipureintro
            refine ⟨false, rfl, ?_⟩
            constructor <;> intro h
            · cases h
            · exact absurd h.1 (by decide)
          · simp only [hHttp, _root_.decide_false, Bool.not_false]
            wp_pures
            wp_load
            wp_pures
            by_cases hHttps : parsed.protocol = [104, 116, 116, 112, 115, 58]
            · simp only [hHttps, _root_.decide_true, Bool.not_true]
              wp_pures
              (try wp_if_false)
              imodintro
              iframe Harray HschemeCell
              ipureintro
              refine ⟨false, rfl, ?_⟩
              constructor <;> intro h
              · cases h
              · exact absurd h.2.1 (by decide)
            · simp only [hHttps, _root_.decide_false, Bool.not_false]
              wp_pures
              (try wp_if_true); wp_pures
              wp_apply wp_checkReference_loc $$ [] with -
              · itrivial
              wp_pures
              wp_load
              wp_pures
              wp_apply (wp_arrayIncludes (parsed.protocol ++ [0x2f, 0x2f, 0x2a])
                (location := allowedOriginHostnames) (fraction := permission.dfrac)
                (elementOwn := strElem) (models := allowedOriginHostnames₀)) $$ [Harray] with Harray
              · iexact Harray
              wp_pures
              by_cases hSchemeMember : (parsed.protocol ++ [0x2f, 0x2f, 0x2a]) ∈ allowedOriginHostnames₀
              · simp only [hSchemeMember, _root_.decide_true]
                imodintro
                iframe Harray HschemeCell
                ipureintro
                refine ⟨true, rfl, ?_⟩
                constructor <;> intro _
                · exact ⟨hHttp, hHttps, hSchemeMember⟩
                · rfl
              · simp only [hSchemeMember, _root_.decide_false]
                imodintro
                iframe Harray HschemeCell
                ipureintro
                refine ⟨false, rfl, ?_⟩
                constructor <;> intro h
                · cases h
                · exact absurd h.2.2 hSchemeMember
        iintro %schemeOut ⟨Harray, HschemeCell, %schemeAllowed, %rfl, %hSchemeIff⟩
        wp_pures
        cases schemeAllowed with
        | true =>
          have hAllowlisted : Intent.originAllowlisted allowedOriginHostnames₀ parsed :=
            Or.inr (hSchemeIff.1 rfl)
          wp_pures
          (try wp_if_false)
          wp_pures
          (try wp_if_false)
          wp_pures
          wp_apply OriginValidationResult.true.wp_alloc
          · itrivial
          iintro %l ⟨Hid, Hok, Horigin, Hhostname⟩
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
            (origin := some header) (hostname := some parsed.hostname)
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
            ipureintro
            exact ensures_true_allowed urlBoundary header allowedOriginHostnames₀ parsed hParse' hEmpty hAllowlisted
        | false =>
          have hSchemeDenied : ¬ (parsed.protocol ≠ utf16 "http:" ∧ parsed.protocol ≠ utf16 "https:" ∧
              (parsed.protocol ++ utf16 "//*") ∈ allowedOriginHostnames₀) :=
            fun hScheme => by have hT := hSchemeIff.2 hScheme; cases hT
          wp_pures
          (try wp_if_true)
          wp_pures
          wp_apply wp_checkReference_loc $$ [] with -
          · itrivial
          wp_pures
          wp_load
          wp_pures
          wp_apply (wp_arrayIncludes parsed.hostname (location := allowedOriginHostnames)
            (fraction := permission.dfrac) (elementOwn := strElem) (models := allowedOriginHostnames₀))
            $$ [Harray] with Harray
          · iexact Harray
          wp_pures
          by_cases hMember : parsed.hostname ∈ allowedOriginHostnames₀
          · have hAllowlisted : Intent.originAllowlisted allowedOriginHostnames₀ parsed := Or.inl hMember
            simp only [hMember, _root_.decide_true, Bool.not_true]
            wp_pures
            (try wp_if_false)
            wp_pures
            wp_apply OriginValidationResult.true.wp_alloc
            · itrivial
            iintro %l ⟨Hid, Hok, Horigin, Hhostname⟩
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
              (origin := some header) (hostname := some parsed.hostname)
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
              ipureintro
              exact ensures_true_allowed urlBoundary header allowedOriginHostnames₀ parsed hParse' hEmpty hAllowlisted
          · have hNotAllowlisted : ¬ Intent.originAllowlisted allowedOriginHostnames₀ parsed := by
              rintro (hIn | hScheme)
              · exact hMember hIn
              · exact hSchemeDenied hScheme
            simp only [hMember, _root_.decide_false, Bool.not_false]
            wp_pures
            (try wp_if_true)
            wp_pures
            wp_apply OriginValidationResult.false.wp_alloc
            · itrivial
            iintro %l ⟨Hid, Hok, Hcode, Hmessage, Horigin, Hhostname⟩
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
              (errorCode := [0x69, 0x6e, 0x76, 0x61, 0x6c, 0x69, 0x64, 0x5f, 0x6f, 0x72, 0x69, 0x67, 0x69, 0x6e])
              (message := [0x49, 0x6e, 0x76, 0x61, 0x6c, 0x69, 0x64, 0x20, 0x4f, 0x72, 0x69, 0x67, 0x69, 0x6e, 0x3a, 0x20] ++ parsed.hostname)
              (originHeader := some header) (hostname := some parsed.hostname)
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
              ipureintro
              exact ensures_false_not_allowed urlBoundary header hNonEmpty allowedOriginHostnames₀ parsed
                hParse' hEmpty hNotAllowlisted _ _ _
    · subst hThrown
      have hParseNone : urlBoundary.parse header = none := hThrownEnsures
      wp_pures
      imodintro
      iapply wp_catch_post_throw
      wp_pures
      wp_apply OriginValidationResult.false.wp_alloc
      · itrivial
      iintro %l ⟨Hid, Hok, Hcode, Hmessage, Horigin, Hhostname⟩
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
        (errorCode := [0x69, 0x6e, 0x76, 0x61, 0x6c, 0x69, 0x64, 0x5f, 0x6f, 0x72, 0x69, 0x67, 0x69, 0x6e, 0x5f, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72])
        (message := [0x49, 0x6e, 0x76, 0x61, 0x6c, 0x69, 0x64, 0x20, 0x4f, 0x72, 0x69, 0x67, 0x69, 0x6e, 0x20, 0x68, 0x65, 0x61, 0x64, 0x65, 0x72, 0x3a, 0x20] ++ header) (originHeader := some header) (hostname := none)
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
        ipureintro
        exact ensures_false_unparseable urlBoundary header hNonEmpty allowedOriginHostnames₀
          (Or.inl hParseNone) _ _ _

theorem validateOriginHeader.wp_proof (_h_new : URL.new.spec (GF := GF))
    (_h_hostname : URL.hostname.spec (GF := GF)) (_h_protocol : URL.protocol.spec (GF := GF)) :
    validateOriginHeader.spec (GF := GF) := by
  exact validateOriginHeader.wp_of_contract

end

end McpMiddlewareExpress.server.server.middleware.originValidation
