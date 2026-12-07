import McpProbeClassifier.Triple.«core-internal».wire.codec.WireCodec.Triples.Defs

namespace McpProbeClassifier.«core-internal».wire.codec.WireCodec
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateResult_1.requires {σ : Type} (_ : validateResult_1.Pre σ) : Prop := True

@[simp] abbrev validateResult_1.ensures {σ : Type} (_ : validateResult_1.Post σ) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `WireCodec.validateResult` is `--external`, so tsleanc checks only its signature. Nothing proves
this spec, and nothing checks the body of `WireCodec.validateResult` against it. Every theorem that
reaches `WireCodec.validateResult` takes it as a hypothesis. -/
abbrev validateResult_1.spec : Prop :=
  ∀ (σ : Type) (M : Val → σ → IProp GF) [∀ v m, Persistent (M v m)] p,
    validateResult_1.triple (GF := GF) σ M p validateResult_1.requires validateResult_1.ensures

end

end McpProbeClassifier.«core-internal».wire.codec.WireCodec
