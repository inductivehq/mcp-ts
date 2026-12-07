import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Boundaries
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev modernOnlyStrictRejection.requires (_ : modernOnlyStrictRejection.Pre) : Prop := True

@[simp] abbrev modernOnlyStrictRejection.ensures (postState : modernOnlyStrictRejection.Post) : Prop :=
  McpInboundClassification.Intent.modernOnlyStrictRules postState.old.route postState.old.supportedVersions postState.ret

@[simp] abbrev modernOnlyStrictRejection.throws (_ : modernOnlyStrictRejection.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev modernOnlyStrictRejection.spec : Prop :=
  ∀ boundary, McpInboundClassification.Intent.InboundContract (GF := GF) boundary →
    ∀ p, modernOnlyStrictRejection.triple (GF := GF) p modernOnlyStrictRejection.requires modernOnlyStrictRejection.ensures
      modernOnlyStrictRejection.throws

end

end McpInboundClassification.src.shared.inboundClassification
