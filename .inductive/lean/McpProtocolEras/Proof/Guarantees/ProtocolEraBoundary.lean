import McpProtocolEras.Specgen
import McpProtocolEras.Link

namespace McpProtocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «a version is modern exactly when it is at least 2026-07-28» :
    McpProtocolEras.Specgen.«a version is modern exactly when it is at least 2026-07-28» := by
  intro hlc GF _
  exact src.shared.protocolEras.isModernProtocolVersion.wp

end McpProtocolEras
