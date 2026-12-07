import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev crossCheckMismatch.requires (_ : crossCheckMismatch.Pre) : Prop := True

@[simp] abbrev crossCheckMismatch.ensures (postState : crossCheckMismatch.Post) : Prop :=
  McpInboundClassification.Intent.RejectsWith postState.ret 400 (-32020)

@[simp] abbrev crossCheckMismatch.throws (_ : crossCheckMismatch.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev crossCheckMismatch.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, crossCheckMismatch.triple (GF := GF) p crossCheckMismatch.requires
      crossCheckMismatch.ensures crossCheckMismatch.throws

end

end McpInboundClassification.src.shared.inboundClassification
