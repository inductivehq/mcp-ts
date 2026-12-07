import McpMiddlewareExpress.TypeLemmas
import McpMiddlewareExpress.Triple.src.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.src.middleware.originValidation.originValidation
import McpMiddlewareExpress.Triple.server.server.middleware.originValidation.Triples.Defs
import McpMiddlewareExpress.Spec.server.server.middleware.originValidation.validateOriginHeader
import McpMiddlewareExpress.Triple.IncomingHttpHeaders.Triples.Defs
import McpMiddlewareExpress.Spec.IncomingHttpHeaders.origin
import McpMiddlewareExpress.Triple.IncomingMessage.Triples.Defs
import McpMiddlewareExpress.Spec.IncomingMessage.headers
import McpMiddlewareExpress.Triple.Response.Triples.Defs
import McpMiddlewareExpress.Spec.Response.json
import McpMiddlewareExpress.Spec.Response.status
import McpMiddlewareExpress.Triple.NextFunction.Triples.Defs
import McpMiddlewareExpress.Spec.NextFunction.call_1

namespace McpMiddlewareExpress.src.middleware.originValidation
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

set_option linter.iris.dupNamespace false in
theorem originValidation.wp_proof
    (h_validateOriginHeader : server.server.middleware.originValidation.validateOriginHeader.spec (GF := GF))
    (h_origin : IncomingHttpHeaders.origin.spec (GF := GF))
    (h_headers : IncomingMessage.headers.spec (GF := GF)) (h_json : Response.json.spec (GF := GF))
    (h_status : Response.status.spec (GF := GF)) (h_call_1 : NextFunction.call_1.spec (GF := GF)) :
    originValidation.spec (GF := GF) := by
  sorry

end

end McpMiddlewareExpress.src.middleware.originValidation
