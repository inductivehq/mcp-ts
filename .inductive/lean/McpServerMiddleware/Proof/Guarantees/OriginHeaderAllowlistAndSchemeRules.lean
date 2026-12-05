import McpServerMiddleware.Specgen
import McpServerMiddleware.Link

namespace McpServerMiddleware
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «an Origin is accepted only by hostname or non-HTTP scheme wildcard» :
    McpServerMiddleware.Specgen.«an Origin is accepted only by hostname or non-HTTP scheme wildcard» := by
  intro hlc GF _ _ urlBoundary hContract permission originHeader allowedOriginHostnames
    allowedOriginHostnames₀
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_apply (src.server.middleware.originValidation.validateOriginHeader.wp_of_contract
    urlBoundary hContract permission originHeader allowedOriginHostnames allowedOriginHostnames₀)
    $$ [Harray] with %outcome Houtcome
  · isplit
    · iexact Harray
    · ipureintro
      trivial
  iapply Hpost
  icases Houtcome with (⟨%returned, %model, %hReturned, Harray, Hresult, %hEnsures⟩ |
    ⟨%thrown, %hThrown, Harray, %hFalse⟩)
  · ileft
    iexists returned, model
    iframe Harray Hresult
    ipureintro
    exact ⟨hReturned, hEnsures.2.2⟩
  · exact absurd hFalse id

end McpServerMiddleware
