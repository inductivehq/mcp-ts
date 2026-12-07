import McpMiddlewareNode.Specgen
import McpMiddlewareNode.Link

namespace McpMiddlewareNode
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the Node Host guard returns true only when valid and writes a 403 JSON-RPC error otherwise» :
    McpMiddlewareNode.Specgen.«the Node Host guard returns true only when valid and writes a 403 JSON-RPC error otherwise» := by
  intro hlc GF _ _ urlBoundary nodeBoundary effOwn hUrlContract hNodeContract hWriteHead hEnd hStringify
  exact src.middleware.hostHeaderValidation.hostHeaderValidation.wp_core
    server.server.middleware.hostHeaderValidation.validateHostHeader.wp_core
    hWriteHead hEnd hStringify
    urlBoundary nodeBoundary effOwn hUrlContract hNodeContract

end McpMiddlewareNode
