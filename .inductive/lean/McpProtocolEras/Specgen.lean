import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Models.ProtocolEraOrder

/-! Specgen intent backing

[[backing]]
cardIds = ["01a2455a-b886-757f-a752-03b1ee2adf60"] # protocol-era-version-partition
theorem = "McpProtocolEras.«legacy and modern version lists partition a list by the first modern version and keep its order»"
module = "McpProtocolEras.Proof.protocolEraVersionPartition"
explanation = "For every permission and every version list, a returned legacyProtocolVersions result is exactly the input versions strictly before 2026-07-28 in UTF-16 lexicographic order, in input order, and a returned modernProtocolVersions result is exactly the versions not before it, in input order. Throwing is not constrained by the card."
proposition = "McpProtocolEras.Specgen.«legacy and modern version lists partition a list by the first modern version and keep its order»"
files = [{ path = ".inductive/lean/McpProtocolEras/Proof/protocolEraVersionPartition.lean", purpose = "Prove the partition claim for legacyProtocolVersions and modernProtocolVersions from the lowered code." }]

[[backing]]
cardIds = ["01a2455a-de6b-7709-ae69-deb9d33e624e"] # protocol-era-boundary
theorem = "McpProtocolEras.«a version is modern exactly when it is not before 2026-07-28 in UTF-16 order»"
module = "McpProtocolEras.Proof.protocolEraBoundary"
explanation = "For every version string, a returned isModernProtocolVersion result is true if and only if the string is greater than or equal to 2026-07-28 in UTF-16 code unit lexicographic order."
proposition = "McpProtocolEras.Specgen.«a version is modern exactly when it is not before 2026-07-28 in UTF-16 order»"
files = [{ path = ".inductive/lean/McpProtocolEras/Proof/protocolEraBoundary.lean", purpose = "Prove the era boundary claim for isModernProtocolVersion." }]
-/

def McpProtocolEras.Specgen.«legacy and modern version lists partition a list by the first modern version and keep its order» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] (permission : InductiveLean.TypeScript.Perm),
    McpProtocolEras.src.shared.protocolEras.legacyProtocolVersions.triple (GF := GF) permission
      (fun _ => True)
      (fun result => result.ret = result.old.versions.filter
        (fun version => decide (version < McpProtocolEras.Models.firstModernProtocolVersion)))
      (fun _ => True) ∧
    McpProtocolEras.src.shared.protocolEras.modernProtocolVersions.triple (GF := GF) permission
      (fun _ => True)
      (fun result => result.ret = result.old.versions.filter
        (fun version => decide (¬ version < McpProtocolEras.Models.firstModernProtocolVersion)))
      (fun _ => True)
)

def McpProtocolEras.Specgen.«a version is modern exactly when it is not before 2026-07-28 in UTF-16 order» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF],
    McpProtocolEras.src.shared.protocolEras.isModernProtocolVersion.triple (GF := GF)
      (fun _ => True)
      (fun result => result.ret = true ↔ McpProtocolEras.Models.isModernVersion result.old.version)
)
