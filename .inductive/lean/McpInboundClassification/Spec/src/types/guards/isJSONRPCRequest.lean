import McpInboundClassification.Triple.src.types.guards.Triples.Defs

namespace McpInboundClassification.src.types.guards
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isJSONRPCRequest.requires (_ : isJSONRPCRequest.Pre) : Prop := True

@[simp] abbrev isJSONRPCRequest.ensures (_ : isJSONRPCRequest.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `isJSONRPCRequest` is `--external`, so tsleanc checks only its signature. Nothing proves this
spec, and nothing checks the body of `isJSONRPCRequest` against it. Every theorem that reaches
`isJSONRPCRequest` takes it as a hypothesis. -/
abbrev isJSONRPCRequest.spec : Prop :=
  isJSONRPCRequest.triple (GF := GF) isJSONRPCRequest.requires isJSONRPCRequest.ensures

end

end McpInboundClassification.src.types.guards
