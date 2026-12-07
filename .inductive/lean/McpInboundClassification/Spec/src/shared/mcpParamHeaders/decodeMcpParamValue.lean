import McpInboundClassification.Triple.src.shared.mcpParamHeaders.Triples.Defs

namespace McpInboundClassification.src.shared.mcpParamHeaders
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev decodeMcpParamValue.requires (_ : decodeMcpParamValue.Pre) : Prop := True

@[simp] abbrev decodeMcpParamValue.ensures (_ : decodeMcpParamValue.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `decodeMcpParamValue` is `--external`, so tsleanc checks only its signature. Nothing proves this
spec, and nothing checks the body of `decodeMcpParamValue` against it. Every theorem that reaches
`decodeMcpParamValue` takes it as a hypothesis. -/
abbrev decodeMcpParamValue.spec : Prop :=
  decodeMcpParamValue.triple (GF := GF) decodeMcpParamValue.requires decodeMcpParamValue.ensures

end

end McpInboundClassification.src.shared.mcpParamHeaders
