import InductiveLean.TypeScript.Unknown.Defs

namespace McpMiddlewareHono

/-- Recorded Hono middleware JSON response events. -/
inductive EffectEvent where
  | json (body : InductiveLean.TypeScript.Unknown) (status : Option Int)

/-- The recorded-effect trace threaded by `--effect` boundaries in this unit. -/
abbrev Eff : Type := List EffectEvent

end McpMiddlewareHono
