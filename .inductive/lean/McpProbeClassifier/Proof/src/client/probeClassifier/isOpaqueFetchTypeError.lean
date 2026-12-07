import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.isOpaqueFetchTypeError
import McpProbeClassifier.Triple.TypeError.Triples.Defs
import McpProbeClassifier.Spec.TypeError.instanceof
import McpProbeClassifier.Triple.Error.Triples.Defs
import McpProbeClassifier.Spec.Error.instanceof
import McpProbeClassifier.Spec.Error.name

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem isOpaqueFetchTypeError.wp_proof
    (h_TypeError_instanceof : TypeError.instanceof.spec (GF := GF))
    (h_Error_instanceof : Error.instanceof.spec (GF := GF)) (h_name : Error.name.spec (GF := GF)) :
    isOpaqueFetchTypeError.spec (GF := GF) := by
  sorry

end

end McpProbeClassifier.src.client.probeClassifier
