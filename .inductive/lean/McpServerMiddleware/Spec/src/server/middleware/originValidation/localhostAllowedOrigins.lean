import McpServerMiddleware.Triple.src.server.middleware.originValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostAllowedOrigins.requires (_ : localhostAllowedOrigins.Pre) : Prop := True

@[simp] abbrev localhostAllowedOrigins.ensures (_ : localhostAllowedOrigins.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev localhostAllowedOrigins.spec : Prop :=
  ∀ p, localhostAllowedOrigins.triple (GF := GF) p localhostAllowedOrigins.requires localhostAllowedOrigins.ensures

end

end McpServerMiddleware.src.server.middleware.originValidation
