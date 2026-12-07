import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev rejection.requires (_ : rejection.Pre) : Prop := True

@[simp] abbrev rejection.ensures (_ : rejection.Post) : Prop := True

@[simp] abbrev rejection.throws (_ : rejection.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev rejection.spec : Prop :=
  ∀ p, rejection.triple (GF := GF) p rejection.requires rejection.ensures rejection.throws

end

end McpInboundClassification.src.shared.inboundClassification
