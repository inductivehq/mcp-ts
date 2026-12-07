import McpMiddlewareExpress.Specgen
import McpMiddlewareExpress.Link

namespace McpMiddlewareExpress
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the Express Host middleware calls next only when valid and answers 403 JSON-RPC otherwise» :
    McpMiddlewareExpress.Specgen.«the Express Host middleware calls next only when valid and answers 403 JSON-RPC otherwise» := by
  intro hlc GF _ _ urlBoundary expressBoundary effOwn hUrlContract hExpressContract hJson hStatus hCall
  exact src.middleware.hostHeaderValidation.hostHeaderValidation.wp_core
    server.server.middleware.hostHeaderValidation.validateHostHeader.wp_core
    hJson hStatus hCall
    urlBoundary expressBoundary effOwn hUrlContract hExpressContract

end McpMiddlewareExpress
