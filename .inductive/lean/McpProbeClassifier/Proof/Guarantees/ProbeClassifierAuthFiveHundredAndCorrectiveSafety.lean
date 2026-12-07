import McpProbeClassifier.Specgen
import McpProbeClassifier.Link

namespace McpProbeClassifier

theorem «a probe verdict is an error for auth, 5xx and network failures, modern for a shared version, and corrective only for a mutual modern version» :
    McpProbeClassifier.Specgen.«a probe verdict is an error for auth, 5xx and network failures, modern for a shared version, and corrective only for a mutual modern version» := by
  intro hlc GF _ _ discoverBoundary hContract permission
  exact src.client.probeClassifier.classifyProbeOutcome.wp_core (GF := GF) discoverBoundary hContract permission

end McpProbeClassifier
