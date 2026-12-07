import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev hasEnvelopeClaim.requires (_ : hasEnvelopeClaim.Pre) : Prop := True

@[simp] abbrev hasEnvelopeClaim.ensures (_ : hasEnvelopeClaim.Post) : Prop := True

@[simp] abbrev hasEnvelopeClaim.throws (_ : hasEnvelopeClaim.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev hasEnvelopeClaim.spec : Prop :=
  hasEnvelopeClaim.triple (GF := GF) hasEnvelopeClaim.requires hasEnvelopeClaim.ensures
    hasEnvelopeClaim.throws

end

end McpInboundClassification.src.shared.envelope
