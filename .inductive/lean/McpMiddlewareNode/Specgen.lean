import McpMiddlewareNode.Types

/-! Specgen intent backing

[[blockers]]
cardId = "01a24d84-0bff-7394-b4ae-e9f49dbc787a" # framework-middleware-host-non-bypass
reason = "The claim is about effects on the framework objects: the 403 status, the JSON-RPC error body and id null written to the response, and whether next() is called. The Node ServerResponse.writeHead and Writable.end, Express Response.status and Response.json, NextFunction, and Hono Context.json and next contracts that the compiler generates for these trusted boundaries have no state and no recorded call, so the program triples can only relate a middleware's returned value to its arguments. They cannot say that a rejected request is answered with 403 and the error payload, or that next() is not called after a rejection. No project or library model of these effects exists, so this part of the claim cannot be stated, and the claim is not weakened to the return value alone."

[[blockers]]
cardId = "01a24d84-0c02-70f6-afa2-888b028e1ded" # framework-middleware-origin-non-bypass
reason = "The claim is about effects on the framework objects: the 403 status, the JSON-RPC error body and id null written to the response, and whether next() is called. The Node ServerResponse.writeHead and Writable.end, Express Response.status and Response.json, NextFunction, and Hono Context.json and next contracts that the compiler generates for these trusted boundaries have no state and no recorded call, so the program triples can only relate a middleware's returned value to its arguments. They cannot say that a rejected request is answered with 403 and the error payload, or that next() is not called after a rejection. No project or library model of these effects exists, so this part of the claim cannot be stated, and the claim is not weakened to the return value alone."
-/
