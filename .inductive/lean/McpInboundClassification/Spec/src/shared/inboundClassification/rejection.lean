import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Boundaries

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev rejection.requires (preState : rejection.Pre) : Prop :=
  preState.error ≠ il_val(null) ∧ preState.error ≠ il_val(undefined)

@[simp] abbrev rejection.ensures (boundary : McpInboundClassification.Intent.InboundBoundary)
    (postState : rejection.Post) : Prop :=
  postState.ret = .reject postState.old.rung postState.old.cell postState.old.httpStatus
    (boundary.errorCode postState.old.error) (boundary.errorMessage postState.old.error)
    (boundary.errorData postState.old.error) postState.old.settled

@[simp] abbrev rejection.throws (_ : rejection.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev rejection.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, rejection.triple (GF := GF) p rejection.requires (rejection.ensures boundary) rejection.throws

end

end McpInboundClassification.src.shared.inboundClassification
