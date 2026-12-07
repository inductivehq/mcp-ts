import McpMiddlewareExpress.Triple.src.middleware.hostHeaderValidation.Triples.Defs

namespace McpMiddlewareExpress.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev hostHeaderValidation.requires (_ : hostHeaderValidation.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev hostHeaderValidation.ensures (_ : hostHeaderValidation.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev hostHeaderValidation.spec : Prop :=
  hostHeaderValidation.triple (GF := GF) .frozen hostHeaderValidation.requires hostHeaderValidation.ensures

end

end McpMiddlewareExpress.src.middleware.hostHeaderValidation
