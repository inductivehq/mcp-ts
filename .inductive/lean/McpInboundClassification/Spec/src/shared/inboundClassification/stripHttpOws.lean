import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev stripHttpOws.requires (_ : stripHttpOws.Pre) : Prop := True

@[simp] abbrev stripHttpOws.ensures (_ : stripHttpOws.Post) : Prop := True

@[simp] abbrev stripHttpOws.throws (_ : stripHttpOws.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev stripHttpOws.spec : Prop :=
  stripHttpOws.triple (GF := GF) stripHttpOws.requires stripHttpOws.ensures stripHttpOws.throws

end

end McpInboundClassification.src.shared.inboundClassification
