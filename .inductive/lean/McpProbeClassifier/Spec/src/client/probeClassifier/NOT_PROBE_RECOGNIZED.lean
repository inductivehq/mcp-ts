import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev NOT_PROBE_RECOGNIZED.requires (_ : NOT_PROBE_RECOGNIZED.Pre) : Prop := True

@[simp] abbrev NOT_PROBE_RECOGNIZED.ensures (_ : NOT_PROBE_RECOGNIZED.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev NOT_PROBE_RECOGNIZED.spec : Prop :=
  NOT_PROBE_RECOGNIZED.triple (GF := GF) NOT_PROBE_RECOGNIZED.requires NOT_PROBE_RECOGNIZED.ensures

end

end McpProbeClassifier.src.client.probeClassifier
