import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateEnvelopeMeta.requires (_ : validateEnvelopeMeta.Pre) : Prop := True

@[simp] abbrev validateEnvelopeMeta.ensures (_ : validateEnvelopeMeta.Post) : Prop := True

@[simp] abbrev validateEnvelopeMeta.throws (_ : validateEnvelopeMeta.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateEnvelopeMeta.spec : Prop :=
  ∀ p, validateEnvelopeMeta.triple (GF := GF) p validateEnvelopeMeta.requires validateEnvelopeMeta.ensures
    validateEnvelopeMeta.throws

end

end McpInboundClassification.src.shared.envelope
