import McpProtocolEras.Specgen
import McpProtocolEras.Proof.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION
import McpProtocolEras.Proof.src.shared.protocolEras.isModernProtocolVersion

open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem McpProtocolEras.«a version is modern exactly when it is not before 2026-07-28 in UTF-16 order» :
    McpProtocolEras.Specgen.«a version is modern exactly when it is not before 2026-07-28 in UTF-16 order» := by
  intro hlc GF _
  exact McpProtocolEras.src.shared.protocolEras.isModernProtocolVersion.wp_proof
    McpProtocolEras.src.shared.protocolEras.FIRST_MODERN_PROTOCOL_VERSION.wp_proof
