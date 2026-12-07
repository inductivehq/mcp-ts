import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.Intent.Boundaries

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev parseRequested.requires (preState : parseRequested.Pre) : Prop :=
  Intent.UnknownNoForeign preState.data ∧ preState.data.isArray = false

@[simp] abbrev parseRequested.ensures (_ : parseRequested.Post) : Prop := True

@[simp] abbrev parseRequested.throws (_ : parseRequested.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev parseRequested.spec : Prop :=
  parseRequested.triple (GF := GF) parseRequested.requires parseRequested.ensures
    parseRequested.throws

end

end McpProbeClassifier.src.client.probeClassifier
