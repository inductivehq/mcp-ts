import McpInboundClassification.Specgen
import McpInboundClassification.Link
import McpInboundClassification.Proof.src.shared.inboundClassification.validateStandardRequestHeaders
import McpInboundClassification.Proof.src.shared.inboundClassification.modernOnlyStrictRejection

namespace McpInboundClassification
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

theorem «standard request headers are enforced with -32020 and a modern-only endpoint refuses legacy routes» :
    McpInboundClassification.Specgen.«standard request headers are enforced with -32020 and a modern-only endpoint refuses legacy routes» := by
  intro hlc GF _ _ boundary hContract permission
  exact ⟨src.shared.inboundClassification.validateStandardRequestHeaders.wp_core (GF := GF)
      src.shared.inboundClassification.mcpNameSource.wp
      src.shared.inboundClassification.stripHttpOws.wp boundary hContract permission,
    src.shared.inboundClassification.modernOnlyStrictRejection.wp_core (GF := GF)
      boundary hContract permission⟩

end McpInboundClassification
