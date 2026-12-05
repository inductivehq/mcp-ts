import McpProtocolEras.Spec.Intent.Predicates
import McpProtocolEras.Triple.src.shared.protocolEras.Triples.Defs

/-! Specgen intent backing

[[backing]]
cardIds = ["01a2455a-b886-757f-a752-03b1ee2adf60"] # protocol-era-version-partition
theorem = "McpProtocolEras.«the era filters keep only legacy or only modern versions in order»"
module = "McpProtocolEras.Proof.Guarantees.ProtocolEraVersionPartition"
explanation = "legacyProtocolVersions returns exactly the input versions strictly before 2026-07-28 and modernProtocolVersions exactly those greater than or equal to it, in the input order, and neither throws. Order is Lean's lexicographic order on UTF-16 code units."
proposition = "McpProtocolEras.Specgen.«the era filters keep only legacy or only modern versions in order»"
files = [{ path = ".inductive/lean/McpProtocolEras/Proof/Guarantees/ProtocolEraVersionPartition.lean", purpose = "Prove the claim from the generated code's specs." }]

[[backing]]
cardIds = ["01a2455a-de6b-7709-ae69-deb9d33e624e"] # protocol-era-boundary
theorem = "McpProtocolEras.«a version is modern exactly when it is at least 2026-07-28»"
module = "McpProtocolEras.Proof.Guarantees.ProtocolEraBoundary"
explanation = "isModernProtocolVersion returns true if and only if the version is greater than or equal to 2026-07-28 in UTF-16 lexicographic order (Lean's order on code-unit lists)."
proposition = "McpProtocolEras.Specgen.«a version is modern exactly when it is at least 2026-07-28»"
files = [{ path = ".inductive/lean/McpProtocolEras/Proof/Guarantees/ProtocolEraBoundary.lean", purpose = "Prove the claim from the generated code's specs." }]
-/

def McpProtocolEras.Specgen.«the era filters keep only legacy or only modern versions in order» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF],
    (∀ (permission : InductiveLean.TypeScript.Perm),
      McpProtocolEras.src.shared.protocolEras.legacyProtocolVersions.triple (GF := GF) permission (fun _ => True)
        (fun post => McpProtocolEras.Intent.legacyVersionsInOrder post.old.versions post.ret)
        (fun _ => False)) ∧
    (∀ (permission : InductiveLean.TypeScript.Perm),
      McpProtocolEras.src.shared.protocolEras.modernProtocolVersions.triple (GF := GF) permission (fun _ => True)
        (fun post => McpProtocolEras.Intent.modernVersionsInOrder post.old.versions post.ret)
        (fun _ => False))
)

def McpProtocolEras.Specgen.«a version is modern exactly when it is at least 2026-07-28» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF],
    McpProtocolEras.src.shared.protocolEras.isModernProtocolVersion.triple (GF := GF) (fun _ => True)
      (fun post => post.ret = true ↔ McpProtocolEras.Intent.IsModernEra post.old.version)
)
