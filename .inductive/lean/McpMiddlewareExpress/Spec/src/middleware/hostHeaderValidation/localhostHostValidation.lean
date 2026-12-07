import McpMiddlewareExpress.Triple.src.middleware.hostHeaderValidation.Triples.Defs

namespace McpMiddlewareExpress.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostHostValidation.requires (_ : localhostHostValidation.Pre) : Prop := True

@[simp] abbrev localhostHostValidation.ensures (_ : localhostHostValidation.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostHostValidation.spec : Prop :=
  localhostHostValidation.triple (GF := GF) localhostHostValidation.requires localhostHostValidation.ensures

end

end McpMiddlewareExpress.src.middleware.hostHeaderValidation
