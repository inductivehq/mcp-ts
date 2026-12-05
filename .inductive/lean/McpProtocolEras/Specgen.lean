import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs
import McpProtocolEras.Spec.ProtocolEraBoundary

/-! Specgen intent backing

[[backing]]
cardIds = ["01a2455a-b886-757f-a752-03b1ee2adf60"] # protocol-era-version-partition
theorem = "McpProtocolEras.«legacy and modern protocol versions partition the list in order»"
module = "McpProtocolEras.Proof.ProtocolEraPartition"
explanation = "For every supported-versions list, legacyProtocolVersions never throws and returns an order-preserving subsequence that holds every copy of each version before 2026-07-28 and nothing else; modernProtocolVersions does the same for versions from 2026-07-28 on. Versions compare as UTF-16 code unit lists."
proposition = "McpProtocolEras.Specgen.«legacy and modern protocol versions partition the list in order»"
files = [{ path = ".inductive/lean/McpProtocolEras/Proof/ProtocolEraPartition.lean", purpose = "Prove the partition claim from the generated triples of the two functions." }]

[[backing]]
cardIds = ["01a2455a-de6b-7709-ae69-deb9d33e624e"] # protocol-era-boundary
theorem = "McpProtocolEras.«a protocol version is modern exactly when it is at least 2026-07-28»"
module = "McpProtocolEras.Proof.ProtocolEraBoundary"
explanation = "isModernProtocolVersion never throws and returns true exactly when the version is at least 2026-07-28 in UTF-16 lexicographic order."
proposition = "McpProtocolEras.Specgen.«a protocol version is modern exactly when it is at least 2026-07-28»"
files = [{ path = ".inductive/lean/McpProtocolEras/Proof/ProtocolEraBoundary.lean", purpose = "Prove the boundary claim from the generated triple of isModernProtocolVersion." }]
-/

def McpProtocolEras.Specgen.«legacy and modern protocol versions partition the list in order» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF] (permission : InductiveLean.TypeScript.Perm),
    McpProtocolEras.src.shared.protocolEras.legacyProtocolVersions.triple (GF := GF) permission
      (fun _ => True)
      (fun post =>
        post.ret.Sublist post.old.versions ∧
        ∀ version : List UInt16,
          post.ret.count version =
            if McpProtocolEras.IsModernProtocolVersion version then 0 else post.old.versions.count version)
      (fun _ => False) ∧
    McpProtocolEras.src.shared.protocolEras.modernProtocolVersions.triple (GF := GF) permission
      (fun _ => True)
      (fun post =>
        post.ret.Sublist post.old.versions ∧
        ∀ version : List UInt16,
          post.ret.count version =
            if McpProtocolEras.IsModernProtocolVersion version then post.old.versions.count version else 0)
      (fun _ => False)
)

def McpProtocolEras.Specgen.«a protocol version is modern exactly when it is at least 2026-07-28» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors}
    [Iris.InductiveLang.InductiveLangGS hlc GF],
    McpProtocolEras.src.shared.protocolEras.isModernProtocolVersion.triple (GF := GF)
      (fun _ => True)
      (fun post => post.ret = true ↔ McpProtocolEras.IsModernProtocolVersion post.old.version)
)
