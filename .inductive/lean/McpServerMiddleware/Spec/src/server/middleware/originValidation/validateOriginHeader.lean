import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateOriginHeader.requires (_ : validateOriginHeader.Pre) : Prop := True

@[simp] abbrev validateOriginHeader.ensures (_ : validateOriginHeader.Post) : Prop := True

@[simp] abbrev validateOriginHeader.throws (_ : validateOriginHeader.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateOriginHeader.spec : Prop :=
  ∀ p, validateOriginHeader.triple (GF := GF) p validateOriginHeader.requires validateOriginHeader.ensures
    validateOriginHeader.throws

end

end McpServerMiddleware.src.server.middleware.originValidation
