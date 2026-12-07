import McpInboundClassification.Triple.src.wire.codec.WireCodec.Triples.Defs

namespace McpInboundClassification.src.wire.codec.WireCodec
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateEnvelopeMeta.requires (_ : validateEnvelopeMeta.Pre) : Prop := True

@[simp] abbrev validateEnvelopeMeta.ensures (_ : validateEnvelopeMeta.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `WireCodec.validateEnvelopeMeta` is `--external`, so tsleanc checks only its signature. Nothing
proves this spec, and nothing checks the body of `WireCodec.validateEnvelopeMeta` against it. Every
theorem that reaches `WireCodec.validateEnvelopeMeta` takes it as a hypothesis. -/
abbrev validateEnvelopeMeta.spec : Prop :=
  ∀ p, validateEnvelopeMeta.triple (GF := GF) p validateEnvelopeMeta.requires validateEnvelopeMeta.ensures

end

end McpInboundClassification.src.wire.codec.WireCodec
