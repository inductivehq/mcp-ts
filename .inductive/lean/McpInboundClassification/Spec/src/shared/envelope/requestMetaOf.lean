import McpInboundClassification.Triple.src.shared.envelope.Triples.Defs
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.envelope
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev requestMetaOf.requires (preState : requestMetaOf.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign preState.params

@[simp] abbrev requestMetaOf.ensures (postState : requestMetaOf.Post) : Prop :=
  (∃ metaEntries, postState.ret = some (.object metaEntries) ∧
    McpInboundClassification.Intent.MetaEntriesOf postState.old.params metaEntries) ∨
  (postState.ret = none ∧
    ∀ metaEntries, ¬ McpInboundClassification.Intent.MetaEntriesOf postState.old.params metaEntries)

@[simp] abbrev requestMetaOf.throws (_ : requestMetaOf.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev requestMetaOf.spec : Prop :=
  requestMetaOf.triple (GF := GF) requestMetaOf.requires requestMetaOf.ensures requestMetaOf.throws

end

end McpInboundClassification.src.shared.envelope
