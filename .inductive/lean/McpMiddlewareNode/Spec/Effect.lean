import InductiveLean.TypeScript.Unknown.Defs

namespace McpMiddlewareNode

/-- Recorded HTTP response events performed by `ServerResponse.writeHead` and `Writable.end`. -/
inductive EffectEvent where
  | writeHead (statusCode : Int) (headers : InductiveLean.TypeScript.Unknown)
  | endBody (chunk : InductiveLean.TypeScript.Unknown)

/-- The recorded-effect trace threaded by `--effect` boundaries in this unit. -/
abbrev Eff : Type := List EffectEvent

end McpMiddlewareNode
