import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs

namespace McpInboundClassification.src.types.errors.ProtocolError
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev data.requires (_ : src.types.errors.ProtocolError.data.Pre) : Prop := True

@[simp] abbrev data.ensures (_ : src.types.errors.ProtocolError.data.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `ProtocolError.data` is `--external`, so tsleanc checks only its signature. Nothing proves this
spec, and nothing checks the body of `ProtocolError.data` against it. Every theorem that reaches
`ProtocolError.data` takes it as a hypothesis. -/
abbrev data.spec : Prop :=
  src.types.errors.ProtocolError.data.triple (GF := GF) src.types.errors.ProtocolError.data.requires src.types.errors.ProtocolError.data.ensures

end

end McpInboundClassification.src.types.errors.ProtocolError
