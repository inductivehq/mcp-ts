import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateHostHeader.requires (_ : validateHostHeader.Pre) : Prop := True

@[simp] abbrev validateHostHeader.ensures (_ : validateHostHeader.Post) : Prop := True

@[simp] abbrev validateHostHeader.throws (_ : validateHostHeader.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateHostHeader.spec : Prop :=
  ∀ p, validateHostHeader.triple (GF := GF) p validateHostHeader.requires validateHostHeader.ensures
    validateHostHeader.throws

end

end McpServerMiddleware.src.server.middleware.hostHeaderValidation
