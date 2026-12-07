import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.isModernProtocolVersion
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION

namespace McpProbeClassifier.«core-internal».shared.protocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

theorem isModernProtocolVersion.wp_proof
    (wp_FIRST_MODERN_PROTOCOL_VERSION : FIRST_MODERN_PROTOCOL_VERSION.spec (GF := GF)) :
    isModernProtocolVersion.spec (GF := GF) := by
  sorry

end

end McpProbeClassifier.«core-internal».shared.protocolEras
