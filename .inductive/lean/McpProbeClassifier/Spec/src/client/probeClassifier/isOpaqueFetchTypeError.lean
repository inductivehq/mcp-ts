import McpProbeClassifier.Triple.src.client.probeClassifier.Triples.Defs

namespace McpProbeClassifier.src.client.probeClassifier
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev isOpaqueFetchTypeError.requires (_ : isOpaqueFetchTypeError.Pre) : Prop := True

@[simp] abbrev isOpaqueFetchTypeError.ensures (_ : isOpaqueFetchTypeError.Post) : Prop := True

@[simp] abbrev isOpaqueFetchTypeError.throws (_ : isOpaqueFetchTypeError.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev isOpaqueFetchTypeError.spec : Prop :=
  isOpaqueFetchTypeError.triple (GF := GF) isOpaqueFetchTypeError.requires isOpaqueFetchTypeError.ensures
    isOpaqueFetchTypeError.throws

end

end McpProbeClassifier.src.client.probeClassifier
