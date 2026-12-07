import McpInboundClassification.Triple.src.types.guards.Triples.Defs

namespace McpInboundClassification.src.types.guards
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isJSONRPCErrorResponse.requires (_ : isJSONRPCErrorResponse.Pre) : Prop := True

@[simp] abbrev isJSONRPCErrorResponse.ensures (_ : isJSONRPCErrorResponse.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `isJSONRPCErrorResponse` is `--external`, so tsleanc checks only its signature. Nothing proves
this spec, and nothing checks the body of `isJSONRPCErrorResponse` against it. Every theorem that
reaches `isJSONRPCErrorResponse` takes it as a hypothesis. -/
abbrev isJSONRPCErrorResponse.spec : Prop :=
  isJSONRPCErrorResponse.triple (GF := GF) isJSONRPCErrorResponse.requires isJSONRPCErrorResponse.ensures

end

end McpInboundClassification.src.types.guards
