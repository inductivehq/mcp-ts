import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateOriginHeader.requires (pre : validateOriginHeader.Pre) : Prop :=
  pre.originHeader = none ∨ pre.originHeader = some none ∨ pre.originHeader = some (some [])

@[simp] abbrev validateOriginHeader.ensures (post : validateOriginHeader.Post) : Prop :=
  ∃ origin hostname, post.ret = OriginValidationResult.Model.true origin hostname

@[simp] abbrev validateOriginHeader.throws (_ : validateOriginHeader.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateOriginHeader.spec : Prop :=
  ∀ p, validateOriginHeader.triple (GF := GF) p validateOriginHeader.requires validateOriginHeader.ensures
    validateOriginHeader.throws

end

end McpServerMiddleware.src.server.middleware.originValidation
