import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev validateHostHeader.requires (pre : validateHostHeader.Pre) : Prop :=
  pre.hostHeader = none ∨ pre.hostHeader = some none ∨ pre.hostHeader = some (some [])

@[simp] abbrev validateHostHeader.ensures (post : validateHostHeader.Post) : Prop :=
  ∃ message hostHeaderEcho hostname,
    post.ret = HostHeaderValidationResult.Model.false
      [0x6D, 0x69, 0x73, 0x73, 0x69, 0x6E, 0x67, 0x5F, 0x68, 0x6F, 0x73, 0x74]
      message hostHeaderEcho hostname

@[simp] abbrev validateHostHeader.throws (_ : validateHostHeader.Thrown) : Prop := False

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

abbrev validateHostHeader.spec : Prop :=
  ∀ p, validateHostHeader.triple (GF := GF) p validateHostHeader.requires validateHostHeader.ensures
    validateHostHeader.throws

end

end McpServerMiddleware.src.server.middleware.hostHeaderValidation
