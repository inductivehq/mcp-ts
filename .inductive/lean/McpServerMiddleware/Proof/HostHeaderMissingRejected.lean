import McpServerMiddleware.Link
import McpServerMiddleware.Specgen

namespace McpServerMiddleware
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «a missing or empty Host header is rejected as missing_host» :
    Specgen.«a missing or empty Host header is rejected as missing_host» := by
  intro hlc GF _ _ permission hHostname hNew
  exact src.server.middleware.hostHeaderValidation.validateHostHeader.wp hHostname hNew permission

end McpServerMiddleware
