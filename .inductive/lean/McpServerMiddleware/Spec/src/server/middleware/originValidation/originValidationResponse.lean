import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev originValidationResponse.requires (_ : originValidationResponse.Pre) : Prop := True

@[simp] abbrev originValidationResponse.ensures (_ : originValidationResponse.Post) : Prop := True

@[simp] abbrev originValidationResponse.throws (_ : originValidationResponse.Thrown) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev originValidationResponse.spec : Prop :=
  ∀ p, originValidationResponse.triple (GF := GF) p originValidationResponse.requires originValidationResponse.ensures
    originValidationResponse.throws

end

end McpServerMiddleware.src.server.middleware.originValidation
