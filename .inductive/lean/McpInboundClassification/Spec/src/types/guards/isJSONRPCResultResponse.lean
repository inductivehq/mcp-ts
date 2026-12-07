import McpInboundClassification.Triple.src.types.guards.Triples.Defs

namespace McpInboundClassification.src.types.guards
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isJSONRPCResultResponse.requires (_ : isJSONRPCResultResponse.Pre) : Prop := True

@[simp] abbrev isJSONRPCResultResponse.ensures (_ : isJSONRPCResultResponse.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `isJSONRPCResultResponse` is `--external`, so tsleanc checks only its signature. Nothing proves
this spec, and nothing checks the body of `isJSONRPCResultResponse` against it. Every theorem that
reaches `isJSONRPCResultResponse` takes it as a hypothesis. -/
abbrev isJSONRPCResultResponse.spec : Prop :=
  isJSONRPCResultResponse.triple (GF := GF) isJSONRPCResultResponse.requires isJSONRPCResultResponse.ensures

end

end McpInboundClassification.src.types.guards
