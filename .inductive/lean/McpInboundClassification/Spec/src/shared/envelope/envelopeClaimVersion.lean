import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev envelopeClaimVersion.requires (_ : envelopeClaimVersion.Pre) : Prop := True

@[simp] abbrev envelopeClaimVersion.ensures (_ : envelopeClaimVersion.Post) : Prop := True

@[simp] abbrev envelopeClaimVersion.throws (_ : envelopeClaimVersion.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev envelopeClaimVersion.spec : Prop :=
  envelopeClaimVersion.triple (GF := GF) envelopeClaimVersion.requires envelopeClaimVersion.ensures
    envelopeClaimVersion.throws

end

end McpInboundClassification.src.shared.envelope
