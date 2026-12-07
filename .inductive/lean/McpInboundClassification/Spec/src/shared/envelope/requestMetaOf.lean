import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev requestMetaOf.requires (_ : requestMetaOf.Pre) : Prop := True

@[simp] abbrev requestMetaOf.ensures (_ : requestMetaOf.Post) : Prop := True

@[simp] abbrev requestMetaOf.throws (_ : requestMetaOf.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev requestMetaOf.spec : Prop :=
  requestMetaOf.triple (GF := GF) requestMetaOf.requires requestMetaOf.ensures requestMetaOf.throws

end

end McpInboundClassification.src.shared.envelope
