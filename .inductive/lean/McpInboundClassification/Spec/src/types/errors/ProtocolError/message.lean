import McpInboundClassification.Triple.src.types.errors.ProtocolError.Triples.Defs

namespace McpInboundClassification.src.types.errors.ProtocolError
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev message.requires (_ : src.types.errors.ProtocolError.message.Pre) : Prop := True

@[simp] abbrev message.ensures (_ : src.types.errors.ProtocolError.message.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `ProtocolError.message` is `--external`, so tsleanc checks only its signature. Nothing proves
this spec, and nothing checks the body of `ProtocolError.message` against it. Every theorem that
reaches `ProtocolError.message` takes it as a hypothesis. -/
abbrev message.spec : Prop :=
  src.types.errors.ProtocolError.message.triple (GF := GF) src.types.errors.ProtocolError.message.requires src.types.errors.ProtocolError.message.ensures

end

end McpInboundClassification.src.types.errors.ProtocolError
