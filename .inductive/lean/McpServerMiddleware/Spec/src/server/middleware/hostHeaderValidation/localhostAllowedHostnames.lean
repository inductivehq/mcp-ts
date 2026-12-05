import McpServerMiddleware.Triple.src.server.middleware.hostHeaderValidation.Triples.Defs

namespace McpServerMiddleware.src.server.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev localhostAllowedHostnames.requires (_ : localhostAllowedHostnames.Pre) : Prop := True

@[simp] abbrev localhostAllowedHostnames.ensures (_ : localhostAllowedHostnames.Post) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

abbrev localhostAllowedHostnames.spec : Prop :=
  ∀ p, localhostAllowedHostnames.triple (GF := GF) p localhostAllowedHostnames.requires localhostAllowedHostnames.ensures

end

end McpServerMiddleware.src.server.middleware.hostHeaderValidation
