import McpMiddlewareHono.TypeLemmas
import McpMiddlewareHono.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Spec.src.middleware.hostHeaderValidation.localhostHostValidation
import McpMiddlewareHono.Spec.src.middleware.hostHeaderValidation.hostHeaderValidation
import McpMiddlewareHono.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Spec.server.server.middleware.hostHeaderValidation.localhostAllowedHostnames

namespace McpMiddlewareHono.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

theorem localhostHostValidation.wp_proof
    (wp_hostHeaderValidation : hostHeaderValidation.spec (GF := GF))
    (h_localhostAllowedHostnames : server.server.middleware.hostHeaderValidation.localhostAllowedHostnames.spec (GF := GF)) :
    localhostHostValidation.spec (GF := GF) := by
  sorry

end

end McpMiddlewareHono.src.middleware.hostHeaderValidation
