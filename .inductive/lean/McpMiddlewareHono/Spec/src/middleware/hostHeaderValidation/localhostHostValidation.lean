import McpMiddlewareHono.Triple.src.middleware.hostHeaderValidation.Triples.Defs

namespace McpMiddlewareHono.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostHostValidation.requires (_ : localhostHostValidation.Pre) : Prop := True

@[simp] abbrev localhostHostValidation.ensures (_ : localhostHostValidation.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostHostValidation.spec : Prop :=
  ∀ I, localhostHostValidation.triple (GF := GF) I localhostHostValidation.requires localhostHostValidation.ensures

end

end McpMiddlewareHono.src.middleware.hostHeaderValidation
