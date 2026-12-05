import McpProtocolEras.Link
import McpProtocolEras.Specgen

namespace McpProtocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «a protocol version is modern exactly when it is at least 2026-07-28» :
    Specgen.«a protocol version is modern exactly when it is at least 2026-07-28» := by
  intro hlc GF _
  exact src.shared.protocolEras.isModernProtocolVersion.wp

end McpProtocolEras
