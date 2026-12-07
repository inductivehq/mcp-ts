import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev mcpNameSource.requires (_ : mcpNameSource.Pre) : Prop := True

@[simp] abbrev mcpNameSource.ensures (_ : mcpNameSource.Post) : Prop := True

@[simp] abbrev mcpNameSource.throws (_ : mcpNameSource.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev mcpNameSource.spec : Prop :=
  ∀ p, mcpNameSource.triple (GF := GF) p mcpNameSource.requires mcpNameSource.ensures
    mcpNameSource.throws

end

end McpInboundClassification.src.shared.inboundClassification
