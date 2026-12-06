import McpServerMiddleware.Specgen
import McpServerMiddleware.Link

namespace McpServerMiddleware
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the Origin response is undefined when valid and a 403 JSON-RPC error otherwise» :
    McpServerMiddleware.Specgen.«the Origin response is undefined when valid and a 403 JSON-RPC error otherwise» := by
  intro hlc GF _ _ urlBoundary fetchBoundary hUrl hFetch permission
  exact src.server.middleware.originValidation.originValidationResponse.wp_of_validateOriginHeader
    src.server.middleware.originValidation.validateOriginHeader.wp_of_contract urlBoundary
    fetchBoundary hUrl hFetch permission

end McpServerMiddleware
