import McpInboundClassification.Triple.src.wire.codec.Triples.Defs

namespace McpInboundClassification.src.wire.codec
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev codecForVersion.requires (_ : codecForVersion.Pre) : Prop := True

@[simp] abbrev codecForVersion.ensures (_ : codecForVersion.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `codecForVersion` is `--external`, so tsleanc checks only its signature. Nothing proves this
spec, and nothing checks the body of `codecForVersion` against it. Every theorem that reaches
`codecForVersion` takes it as a hypothesis. -/
abbrev codecForVersion.spec : Prop :=
  codecForVersion.triple (GF := GF) codecForVersion.requires codecForVersion.ensures

end

end McpInboundClassification.src.wire.codec
