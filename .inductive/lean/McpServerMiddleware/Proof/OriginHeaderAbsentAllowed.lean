import McpServerMiddleware.Link
import McpServerMiddleware.Specgen

namespace McpServerMiddleware
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «a missing or empty Origin header is allowed» :
    Specgen.«a missing or empty Origin header is allowed» := by
  intro hlc GF _ _ permission hNew hHostname hProtocol
  exact src.server.middleware.originValidation.validateOriginHeader.wp hNew hHostname hProtocol permission

end McpServerMiddleware
