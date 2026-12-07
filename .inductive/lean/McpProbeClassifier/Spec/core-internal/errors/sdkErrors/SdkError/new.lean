import McpProbeClassifier.Triple.«core-internal».errors.sdkErrors.SdkError.Triples.Defs

namespace McpProbeClassifier.«core-internal».errors.sdkErrors.SdkError
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev new.requires (_ : new.Pre) : Prop := True

@[simp] abbrev new.ensures (_ : new.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `new SdkError` is `--external`, so tsleanc checks only its signature. Nothing proves this spec,
and nothing checks the body of `new SdkError` against it. Every theorem that reaches `new SdkError`
takes it as a hypothesis. -/
abbrev new.spec : Prop :=
  new.triple (GF := GF) new.requires new.ensures

end

end McpProbeClassifier.«core-internal».errors.sdkErrors.SdkError
