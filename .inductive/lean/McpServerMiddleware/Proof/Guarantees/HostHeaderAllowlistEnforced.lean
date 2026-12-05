import McpServerMiddleware.Specgen
import McpServerMiddleware.Link

namespace McpServerMiddleware
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «a Host header is accepted only for an allowed hostname» :
    McpServerMiddleware.Specgen.«a Host header is accepted only for an allowed hostname» := by
  intro hlc GF _ _ urlBoundary hContract permission hostHeader allowedHostnames allowedHostnames₀
  have hTriple := src.server.middleware.hostHeaderValidation.validateHostHeader.wp_core (GF := GF)
    urlBoundary hContract permission hostHeader allowedHostnames allowedHostnames₀
  iintro %post ⟨Harray, %hRequires⟩ Hpost
  wp_apply hTriple $$ [Harray] with %result Hresult
  · isplitl [Harray]
    · iexact Harray
    · ipureintro
      trivial
  iapply Hpost
  icases Hresult with (⟨%returned, %returnedModel, %hResult, Harray, Hreturned, %hEnsures⟩ | ⟨%thrown, %hResult, -, %hThrows⟩)
  · ileft
    iexists returned, returnedModel
    iframe Harray Hreturned
    ipureintro
    exact ⟨hResult, hEnsures.2⟩
  · exact absurd hThrows (by simp)

end McpServerMiddleware
