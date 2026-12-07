import McpServerEventBus.Specgen
import McpServerEventBus.Link
import McpServerEventBus.Proof.src.server.serverEventBus.honoredSubset

namespace McpServerEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «the honored subset keeps a requested flag or subscription list only when the server capabilities allow it» :
    McpServerEventBus.Specgen.«the honored subset keeps a requested flag or subscription list only when the server capabilities allow it» := by
  intro hlc GF _ permission
  exact src.server.serverEventBus.honoredSubset.wp_core permission

end McpServerEventBus
