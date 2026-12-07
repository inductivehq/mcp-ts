import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isPlainObject.requires (_ : isPlainObject.Pre) : Prop := True

@[simp] abbrev isPlainObject.ensures (_ : isPlainObject.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev isPlainObject.spec : Prop :=
  isPlainObject.triple (GF := GF) isPlainObject.requires isPlainObject.ensures

end

end McpInboundClassification.src.shared.inboundClassification
