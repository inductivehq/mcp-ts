import McpProtocolEras.Specgen
import McpProtocolEras.Link

namespace McpProtocolEras
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the era filters keep only legacy or only modern versions in order» :
    McpProtocolEras.Specgen.«the era filters keep only legacy or only modern versions in order» := by
  intro hlc GF _
  exact ⟨src.shared.protocolEras.legacyProtocolVersions.wp,
    src.shared.protocolEras.modernProtocolVersions.wp⟩

end McpProtocolEras
