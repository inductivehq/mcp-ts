import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev parseSupportedList.requires (_ : parseSupportedList.Pre) : Prop := True

@[simp] abbrev parseSupportedList.ensures (_ : parseSupportedList.Post) : Prop := True

@[simp] abbrev parseSupportedList.throws (_ : parseSupportedList.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev parseSupportedList.spec : Prop :=
  ∀ p, parseSupportedList.triple (GF := GF) p parseSupportedList.requires parseSupportedList.ensures
    parseSupportedList.throws

end

end McpProbeClassifier.src.client.probeClassifier
