import McpInboundClassification.Triple.src.types.guards.Triples.Defs

namespace McpInboundClassification.src.types.guards
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isJSONRPCNotification.requires (_ : isJSONRPCNotification.Pre) : Prop := True

@[simp] abbrev isJSONRPCNotification.ensures (_ : isJSONRPCNotification.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `isJSONRPCNotification` is `--external`, so tsleanc checks only its signature. Nothing proves
this spec, and nothing checks the body of `isJSONRPCNotification` against it. Every theorem that
reaches `isJSONRPCNotification` takes it as a hypothesis. -/
abbrev isJSONRPCNotification.spec : Prop :=
  isJSONRPCNotification.triple (GF := GF) isJSONRPCNotification.requires isJSONRPCNotification.ensures

end

end McpInboundClassification.src.types.guards
