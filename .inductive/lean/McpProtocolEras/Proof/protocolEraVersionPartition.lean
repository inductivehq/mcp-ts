import McpProtocolEras.Specgen
import McpProtocolEras.Proof.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION
import McpProtocolEras.Proof.src.shared.protocolEras.isModernProtocolVersion
import McpProtocolEras.Proof.src.shared.protocolEras.legacyProtocolVersions
import McpProtocolEras.Proof.src.shared.protocolEras.modernProtocolVersions

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem McpProtocolEras.«legacy and modern version lists partition a list by the first modern version and keep its order» :
    McpProtocolEras.Specgen.«legacy and modern version lists partition a list by the first modern version and keep its order» := by
  intro hlc GF _ permission
  have hIsModern := McpProtocolEras.src.shared.protocolEras.isModernProtocolVersion.wp_proof
    (McpProtocolEras.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION.wp_proof (GF := GF))
  exact ⟨McpProtocolEras.src.shared.protocolEras.legacyProtocolVersions.wp_proof hIsModern permission,
    McpProtocolEras.src.shared.protocolEras.modernProtocolVersions.wp_proof hIsModern permission⟩
