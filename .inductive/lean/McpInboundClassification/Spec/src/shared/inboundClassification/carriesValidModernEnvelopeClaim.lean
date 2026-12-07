import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev carriesValidModernEnvelopeClaim.requires (_ : carriesValidModernEnvelopeClaim.Pre) : Prop := True

@[simp] abbrev carriesValidModernEnvelopeClaim.ensures (_ : carriesValidModernEnvelopeClaim.Post) : Prop := True

@[simp] abbrev carriesValidModernEnvelopeClaim.throws (_ : carriesValidModernEnvelopeClaim.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev carriesValidModernEnvelopeClaim.spec : Prop :=
  carriesValidModernEnvelopeClaim.triple (GF := GF) carriesValidModernEnvelopeClaim.requires carriesValidModernEnvelopeClaim.ensures
    carriesValidModernEnvelopeClaim.throws

end

end McpInboundClassification.src.shared.inboundClassification
