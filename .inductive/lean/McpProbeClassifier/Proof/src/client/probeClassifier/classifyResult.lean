import McpProbeClassifier.TypeLemmas
import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs
import McpProbeClassifier.Spec.src.client.probeClassifier.classifyResult
import McpProbeClassifier.Triple.«core-internal».wire.codec.WireCodec.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».wire.codec.WireCodec.validateResult_1
import McpProbeClassifier.Triple.«core-internal».wire.codec.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».wire.codec.codecForVersion
import McpProbeClassifier.Spec.«core-internal».wire.codec.MODERN_WIRE_REVISION
import McpProbeClassifier.Triple.«core-internal».types.errors.UnsupportedProtocolVersionError.Triples.Defs
import McpProbeClassifier.Spec.«core-internal».types.errors.UnsupportedProtocolVersionError.new

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem classifyResult.wp_proof
    (h_validateResult_1 : «core-internal».wire.codec.WireCodec.validateResult_1.spec (GF := GF))
    (h_codecForVersion : «core-internal».wire.codec.codecForVersion.spec (GF := GF))
    (wp_MODERN_WIRE_REVISION : «core-internal».wire.codec.MODERN_WIRE_REVISION.spec (GF := GF))
    (h_new : «core-internal».types.errors.UnsupportedProtocolVersionError.new.spec (GF := GF)) :
    classifyResult.spec (GF := GF) := by
  sorry

end

end McpProbeClassifier.src.client.probeClassifier
