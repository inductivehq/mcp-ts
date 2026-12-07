import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs

namespace McpInboundClassification.src.types.errors.ProtocolError
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev code.requires (_ : src.types.errors.ProtocolError.code.Pre) : Prop := True

@[simp] abbrev code.ensures (_ : src.types.errors.ProtocolError.code.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `ProtocolError.code` is `--external`, so tsleanc checks only its signature. Nothing proves this
spec, and nothing checks the body of `ProtocolError.code` against it. Every theorem that reaches
`ProtocolError.code` takes it as a hypothesis. -/
abbrev code.spec : Prop :=
  src.types.errors.ProtocolError.code.triple (GF := GF) src.types.errors.ProtocolError.code.requires src.types.errors.ProtocolError.code.ensures

end

end McpInboundClassification.src.types.errors.ProtocolError
