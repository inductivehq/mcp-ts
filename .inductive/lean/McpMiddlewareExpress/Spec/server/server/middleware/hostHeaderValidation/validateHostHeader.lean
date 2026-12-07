import McpMiddlewareExpress.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateHostHeader.requires (_ : validateHostHeader.Pre) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateHostHeader.ensures (_ : validateHostHeader.Post) : Prop := True

set_option linter.iris.dupNamespace false in
@[simp] abbrev validateHostHeader.throws (_ : validateHostHeader.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
abbrev validateHostHeader.spec : Prop :=
  ∀ p, validateHostHeader.triple (GF := GF) p validateHostHeader.requires validateHostHeader.ensures validateHostHeader.throws

end

end McpMiddlewareExpress.server.server.middleware.hostHeaderValidation
