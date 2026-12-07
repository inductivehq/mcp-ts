import McpServerEventBus.Specgen
import McpServerEventBus.Link
import McpServerEventBus.Proof.src.server.serverEventBus.listenFilterAccepts

namespace McpServerEventBus
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «a subscription filter accepts a list-changed event only when its flag is true and a resource update only when it lists the URI» :
    McpServerEventBus.Specgen.«a subscription filter accepts a list-changed event only when its flag is true and a resource update only when it lists the URI» := by
  intro hlc GF _ permission
  exact src.server.serverEventBus.listenFilterAccepts.wp_core permission

end McpServerEventBus
