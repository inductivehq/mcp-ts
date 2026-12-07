import McpMiddlewareExpress.Specgen
import McpMiddlewareExpress.Link

namespace McpMiddlewareExpress
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the Express Origin middleware calls next only when valid and answers 403 JSON-RPC otherwise» :
    McpMiddlewareExpress.Specgen.«the Express Origin middleware calls next only when valid and answers 403 JSON-RPC otherwise» := by
  intro hlc GF _ _ urlBoundary expressBoundary effOwn hUrlContract hExpressContract hJson hStatus hCall
  exact src.middleware.originValidation.originValidation.wp_core
    server.server.middleware.originValidation.validateOriginHeader.wp_of_contract
    hJson hStatus hCall
    urlBoundary expressBoundary effOwn hUrlContract hExpressContract

end McpMiddlewareExpress
