import McpMiddlewareHono.Specgen
import McpMiddlewareHono.Link

namespace McpMiddlewareHono
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the Hono Origin middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise» :
    McpMiddlewareHono.Specgen.«the Hono Origin middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise» := by
  intro hlc GF _ _ urlBoundary honoBoundary effOwn hUrlContract hHonoContract hJson I
  exact src.middleware.originValidation.originValidation.wp_core
    server.server.middleware.originValidation.validateOriginHeader.wp_of_contract
    hJson
    urlBoundary honoBoundary effOwn hUrlContract hHonoContract I

end McpMiddlewareHono
