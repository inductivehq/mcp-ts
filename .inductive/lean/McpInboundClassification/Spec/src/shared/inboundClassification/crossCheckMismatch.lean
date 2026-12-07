import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev crossCheckMismatch.requires (_ : crossCheckMismatch.Pre) : Prop := True

@[simp] abbrev crossCheckMismatch.ensures (_ : crossCheckMismatch.Post) : Prop := True

@[simp] abbrev crossCheckMismatch.throws (_ : crossCheckMismatch.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev crossCheckMismatch.spec : Prop :=
  ∀ p, crossCheckMismatch.triple (GF := GF) p crossCheckMismatch.requires crossCheckMismatch.ensures
    crossCheckMismatch.throws

end

end McpInboundClassification.src.shared.inboundClassification
