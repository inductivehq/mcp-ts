import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Boundaries

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyBatch.requires (preState : classifyBatch.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign (.array preState.body)

@[simp] abbrev classifyBatch.ensures (postState : classifyBatch.Post) : Prop :=
  postState.ret = .legacy [0x62, 0x61, 0x74, 0x63, 0x68] none ∨
  ∃ rung cell message data settled, postState.ret = .reject rung cell 400 (-32600) message data settled

@[simp] abbrev classifyBatch.throws (_ : classifyBatch.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyBatch.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, classifyBatch.triple (GF := GF) p classifyBatch.requires classifyBatch.ensures classifyBatch.throws

end

end McpInboundClassification.src.shared.inboundClassification
