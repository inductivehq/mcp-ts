import McpServerEventBus.Specgen
import McpServerEventBus.Link
import McpServerEventBus.Proof.src.server.serverEventBus.serverEventToNotification

namespace McpServerEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «a server event maps to its notification method and params» :
    McpServerEventBus.Specgen.«a server event maps to its notification method and params» := by
  intro hlc GF _ permission
  exact src.server.serverEventBus.serverEventToNotification.wp_core permission

end McpServerEventBus
