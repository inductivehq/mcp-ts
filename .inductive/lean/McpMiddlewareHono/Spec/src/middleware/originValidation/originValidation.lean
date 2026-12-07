import McpMiddlewareHono.Triple.src.middleware.originValidation.Triples.Defs

namespace McpMiddlewareHono.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev originValidation.requires (_ : originValidation.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev originValidation.ensures (_ : originValidation.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev originValidation.spec : Prop :=
  ∀ I, originValidation.triple (GF := GF) I .frozen originValidation.requires originValidation.ensures

end

end McpMiddlewareHono.src.middleware.originValidation
