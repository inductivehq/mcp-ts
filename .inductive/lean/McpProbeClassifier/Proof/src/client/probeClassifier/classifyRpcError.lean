import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyRpcError
import McpProbeClassifier.Spec.src.client.probeClassifier.UNSUPPORTED_PROTOCOL_VERSION
import McpProbeClassifier.Spec.src.client.probeClassifier.parseSupportedList
import McpProbeClassifier.Spec.src.client.probeClassifier.parseRequested
import McpProbeClassifier.Triple.«core-internal».types.errors.UnsupportedProtocolVersionError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».types.errors.UnsupportedProtocolVersionError.new
import McpProbeClassifier.Triple.«core-internal».shared.protocolEras.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».shared.protocolEras.modernProtocolVersions
import McpProbeClassifier.Spec.src.client.probeClassifier.NOT_PROBE_RECOGNIZED

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyRpcError.wp_proof
    (wp_UNSUPPORTED_PROTOCOL_VERSION : UNSUPPORTED_PROTOCOL_VERSION.spec (GF := GF))
    (wp_parseSupportedList : parseSupportedList.spec (GF := GF))
    (wp_parseRequested : parseRequested.spec (GF := GF))
    (h_new : «core-internal».types.errors.UnsupportedProtocolVersionError.new.spec (GF := GF))
    (wp_modernProtocolVersions : «core-internal».shared.protocolEras.modernProtocolVersions.spec (GF := GF))
    (wp_NOT_PROBE_RECOGNIZED : NOT_PROBE_RECOGNIZED.spec (GF := GF)) :
    classifyRpcError.spec (GF := GF) := by
  sorry

end

end McpProbeClassifier.src.client.probeClassifier
