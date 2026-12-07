import McpMiddlewareNode.Specgen
import McpMiddlewareNode.Link

namespace McpMiddlewareNode
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the Node Origin guard returns true only when valid and writes a 403 JSON-RPC error otherwise» :
    McpMiddlewareNode.Specgen.«the Node Origin guard returns true only when valid and writes a 403 JSON-RPC error otherwise» := by
  intro hlc GF _ _ urlBoundary nodeBoundary effOwn hUrlContract hNodeContract hWriteHead hEnd hStringify
  exact src.middleware.originValidation.originValidation.wp_core
    server.server.middleware.originValidation.validateOriginHeader.wp_of_contract
    hWriteHead hEnd hStringify
    urlBoundary nodeBoundary effOwn hUrlContract hNodeContract

end McpMiddlewareNode
