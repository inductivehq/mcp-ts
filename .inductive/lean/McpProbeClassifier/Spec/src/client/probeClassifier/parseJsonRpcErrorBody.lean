import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev parseJsonRpcErrorBody.requires (_ : parseJsonRpcErrorBody.Pre) : Prop := True

@[simp] abbrev parseJsonRpcErrorBody.ensures (_ : parseJsonRpcErrorBody.Post) : Prop := True

@[simp] abbrev parseJsonRpcErrorBody.throws (_ : parseJsonRpcErrorBody.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev parseJsonRpcErrorBody.spec : Prop :=
  ∀ p, parseJsonRpcErrorBody.triple (GF := GF) p parseJsonRpcErrorBody.requires parseJsonRpcErrorBody.ensures
    parseJsonRpcErrorBody.throws

end

end McpProbeClassifier.src.client.probeClassifier
