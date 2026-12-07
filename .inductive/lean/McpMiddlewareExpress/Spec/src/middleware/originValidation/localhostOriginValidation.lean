import McpMiddlewareExpress.Triple.src.middleware.originValidation.Triples.Defs

namespace McpMiddlewareExpress.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostOriginValidation.requires (_ : localhostOriginValidation.Pre) : Prop := True

@[simp] abbrev localhostOriginValidation.ensures (_ : localhostOriginValidation.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev localhostOriginValidation.spec : Prop :=
  localhostOriginValidation.triple (GF := GF) localhostOriginValidation.requires localhostOriginValidation.ensures

end

end McpMiddlewareExpress.src.middleware.originValidation
