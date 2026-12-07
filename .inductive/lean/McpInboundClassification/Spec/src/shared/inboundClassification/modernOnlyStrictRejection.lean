import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev modernOnlyStrictRejection.requires (_ : modernOnlyStrictRejection.Pre) : Prop := True

@[simp] abbrev modernOnlyStrictRejection.ensures (_ : modernOnlyStrictRejection.Post) : Prop := True

@[simp] abbrev modernOnlyStrictRejection.throws (_ : modernOnlyStrictRejection.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev modernOnlyStrictRejection.spec : Prop :=
  ∀ p, modernOnlyStrictRejection.triple (GF := GF) p modernOnlyStrictRejection.requires modernOnlyStrictRejection.ensures
    modernOnlyStrictRejection.throws

end

end McpInboundClassification.src.shared.inboundClassification
