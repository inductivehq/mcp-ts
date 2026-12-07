import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.Intent.Boundaries

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateEnvelopeMeta.requires (_ : validateEnvelopeMeta.Pre) : Prop := True

@[simp] abbrev validateEnvelopeMeta.ensures (boundary : McpInboundClassification.Intent.InboundBoundary)
    (postState : validateEnvelopeMeta.Post) : Prop :=
  postState.ret = boundary.envelopeIssues postState.old.«meta»

@[simp] abbrev validateEnvelopeMeta.throws (_ : validateEnvelopeMeta.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateEnvelopeMeta.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, validateEnvelopeMeta.triple (GF := GF) p validateEnvelopeMeta.requires
      (validateEnvelopeMeta.ensures boundary) validateEnvelopeMeta.throws

end

end McpInboundClassification.src.shared.envelope
