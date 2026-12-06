import McpServerMiddleware.Specgen
import McpServerMiddleware.Link

namespace McpServerMiddleware
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the Host response is undefined when valid and a 403 JSON-RPC error otherwise» :
    McpServerMiddleware.Specgen.«the Host response is undefined when valid and a 403 JSON-RPC error otherwise» := by
  intro hlc GF _ _ urlBoundary fetchBoundary hUrlContract hFetchContract permission request allowedHostnames allowedHostnames₀
  have hTriple := src.server.middleware.hostHeaderValidation.hostHeaderValidationResponse.wp_core (GF := GF)
    src.server.middleware.hostHeaderValidation.validateHostHeader.wp_core urlBoundary fetchBoundary
    hUrlContract hFetchContract permission request allowedHostnames allowedHostnames₀
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_apply hTriple $$ [Harray] with %result Hresult
  · isplitl [Harray]
    · iexact Harray
    · ipureintro
      exact hRequires
  iapply Hpost
  icases Hresult with (⟨%returned, %hResult, Harray, %hEnsures⟩ | ⟨%thrown, %hResult, -, %hThrows⟩)
  · ileft
    iexists returned
    iframe Harray
    ipureintro
    exact ⟨hResult, hEnsures⟩
  · exact absurd hThrows (by simp)

end McpServerMiddleware
