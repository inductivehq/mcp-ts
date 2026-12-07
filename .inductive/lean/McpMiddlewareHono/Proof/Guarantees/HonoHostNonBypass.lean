import McpMiddlewareHono.Specgen
import McpMiddlewareHono.Link

namespace McpMiddlewareHono
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the Hono Host middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise» :
    McpMiddlewareHono.Specgen.«the Hono Host middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise» := by
  intro hlc GF _ _ urlBoundary honoBoundary effOwn hUrlContract hHonoContract hJson I
  exact src.middleware.hostHeaderValidation.hostHeaderValidation.wp_core
    server.server.middleware.hostHeaderValidation.validateHostHeader.wp_core
    hJson
    urlBoundary honoBoundary effOwn hUrlContract hHonoContract I

end McpMiddlewareHono
