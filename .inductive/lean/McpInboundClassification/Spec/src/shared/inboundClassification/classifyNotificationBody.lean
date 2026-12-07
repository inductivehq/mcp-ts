import McpInboundClassification.Triple.src.shared.inboundClassification.Triples.Defs

namespace McpInboundClassification.src.shared.inboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev classifyNotificationBody.requires (_ : classifyNotificationBody.Pre) : Prop := True

@[simp] abbrev classifyNotificationBody.ensures (_ : classifyNotificationBody.Post) : Prop := True

@[simp] abbrev classifyNotificationBody.throws (_ : classifyNotificationBody.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev classifyNotificationBody.spec : Prop :=
  ∀ p, classifyNotificationBody.triple (GF := GF) p classifyNotificationBody.requires classifyNotificationBody.ensures
    classifyNotificationBody.throws

end

end McpInboundClassification.src.shared.inboundClassification
