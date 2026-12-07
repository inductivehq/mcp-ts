import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateOriginHeader.requires (_ : validateOriginHeader.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateOriginHeader.ensures (_ : validateOriginHeader.Post) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateOriginHeader.throws (_ : validateOriginHeader.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev validateOriginHeader.spec : Prop :=
  ∀ p, validateOriginHeader.triple (GF := GF) p validateOriginHeader.requires validateOriginHeader.ensures validateOriginHeader.throws

end

end McpMiddlewareExpress.server.server.middleware.originValidation
