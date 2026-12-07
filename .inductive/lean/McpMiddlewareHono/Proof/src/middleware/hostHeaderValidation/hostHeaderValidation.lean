import McpMiddlewareHono.TypeLemmas
import McpMiddlewareHono.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Spec.src.middleware.hostHeaderValidation.hostHeaderValidation
import McpMiddlewareHono.Triple.server.server.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Spec.server.server.middleware.hostHeaderValidation.validateHostHeader
import McpMiddlewareHono.Triple.HonoRequest.Triples.Defs
import McpMiddlewareHono.Spec.HonoRequest.header_2
import McpMiddlewareHono.Triple.Context.Triples.Defs
import McpMiddlewareHono.Spec.Context.req
import McpMiddlewareHono.Spec.Context.json_1

namespace McpMiddlewareHono.src.middleware.hostHeaderValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
theorem hostHeaderValidation.wp_proof
    (h_validateHostHeader : server.server.middleware.hostHeaderValidation.validateHostHeader.spec (GF := GF))
    (h_header_2 : HonoRequest.header_2.spec (GF := GF)) (h_req : Context.req.spec (GF := GF))
    (h_json_1 : Context.json_1.spec (GF := GF)) :
    hostHeaderValidation.spec (GF := GF) := by
  sorry

end

end McpMiddlewareHono.src.middleware.hostHeaderValidation
