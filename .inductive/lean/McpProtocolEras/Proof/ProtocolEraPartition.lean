import McpProtocolEras.Link
import McpProtocolEras.Specgen

namespace McpProtocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «legacy and modern protocol versions partition the list in order» :
    Specgen.«legacy and modern protocol versions partition the list in order» := by
  intro hlc GF _ permission
  exact ⟨src.shared.protocolEras.legacyProtocolVersions.wp permission,
    src.shared.protocolEras.modernProtocolVersions.wp permission⟩

end McpProtocolEras
