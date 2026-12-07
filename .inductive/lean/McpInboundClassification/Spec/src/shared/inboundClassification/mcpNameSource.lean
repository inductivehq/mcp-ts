import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs
import McpInboundClassification.Spec.Intent.Predicates

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev mcpNameSource.requires (preState : mcpNameSource.Pre) : Prop :=
  McpInboundClassification.Intent.UnknownNoForeign preState.params

@[simp] abbrev mcpNameSource.ensures (postState : mcpNameSource.Post) : Prop :=
  ((¬ ∃ field, McpInboundClassification.Intent.McpNameSourceField postState.old.method field) →
    postState.ret = none) ∧
  (∀ field, McpInboundClassification.Intent.McpNameSourceField postState.old.method field →
    postState.ret = some {
      field := field,
      value := McpInboundClassification.Intent.paramString postState.old.params field
    })

@[simp] abbrev mcpNameSource.throws (_ : mcpNameSource.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev mcpNameSource.spec : Prop :=
  ∀ p, mcpNameSource.triple (GF := GF) p mcpNameSource.requires mcpNameSource.ensures mcpNameSource.throws

end

end McpInboundClassification.src.shared.inboundClassification
