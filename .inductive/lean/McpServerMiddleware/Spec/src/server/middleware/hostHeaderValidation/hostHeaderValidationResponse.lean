import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev hostHeaderValidationResponse.requires (_ : hostHeaderValidationResponse.Pre) : Prop := True

@[simp] abbrev hostHeaderValidationResponse.ensures (_ : hostHeaderValidationResponse.Post) : Prop := True

@[simp] abbrev hostHeaderValidationResponse.throws (_ : hostHeaderValidationResponse.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev hostHeaderValidationResponse.spec : Prop :=
  ∀ p, hostHeaderValidationResponse.triple (GF := GF) p hostHeaderValidationResponse.requires hostHeaderValidationResponse.ensures
    hostHeaderValidationResponse.throws

end

end McpServerMiddleware.src.server.middleware.hostHeaderValidation
