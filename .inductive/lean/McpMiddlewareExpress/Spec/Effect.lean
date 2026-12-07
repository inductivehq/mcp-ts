import InductiveLean.TypeScript.Unknown.Defs

namespace McpMiddlewareExpress

/-- Recorded Express middleware response / continuation events. -/
inductive EffectEvent where
  | status (code : Int)
  | json (body : InductiveLean.TypeScript.Unknown)
  | nextCalled

/-- The recorded-effect trace threaded by `--effect` boundaries in this unit. -/
abbrev Eff : Type := List EffectEvent

end McpMiddlewareExpress
