import McpServerMiddleware.Triple.URL.Triples.Defs
import McpServerMiddleware.Triple.Headers.Triples.Defs
import McpServerMiddleware.Triple.Request.Triples.Defs
import McpServerMiddleware.Triple.Response.Triples.Defs
import InductiveLean.Web

namespace McpServerMiddleware.Intent
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript InductiveLean.Web

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF] [Impls]

/-- Trusted WHATWG URL boundary: the runtime's `new URL`, `URL.hostname` and `URL.protocol`
behave as the abstract parser `urlBoundary` says. `new URL` throws exactly when the parser rejects
the input. -/
def UrlContract (urlBoundary : UrlBoundary) : Prop :=
  McpServerMiddleware.URL.new.triple (GF := GF) (fun _ => True)
    (fun post => urlBoundary.newEnsures post.old.input post.ret)
    (fun thrown => urlBoundary.newThrows thrown.old.input) ∧
  McpServerMiddleware.URL.hostname.triple (GF := GF)
    (fun pre => urlBoundary.validUrl pre.self)
    (fun post => urlBoundary.hostnameEnsures post.old.self post.ret) ∧
  McpServerMiddleware.URL.protocol.triple (GF := GF)
    (fun pre => urlBoundary.validUrl pre.self)
    (fun post => urlBoundary.protocolEnsures post.old.self post.ret)

/-- Trusted Web Fetch boundary: `Request.headers` gives the request's (non-nullish) `Headers`
object, `Headers.get` looks a header up in it, and `Response.json` builds the response that
`fetchBoundary` relates to its body and init options. -/
def FetchContract (fetchBoundary : FetchBoundary) : Prop :=
  McpServerMiddleware.Request.headers.triple (GF := GF) (fun _ => True)
    (fun post => fetchBoundary.requestHeadersEnsures post.old.self post.ret ∧
      post.ret ≠ il_val(null) ∧ post.ret ≠ il_val(undefined)) ∧
  McpServerMiddleware.Headers.get.triple (GF := GF) (fun _ => True)
    (fun post => fetchBoundary.headersGetEnsures post.old.self post.old.name post.ret) ∧
  McpServerMiddleware.Response.json.triple (GF := GF) (fun _ => True)
    (fun post => fetchBoundary.responseJsonEnsures post.old.data post.old.init post.ret)

end

end McpServerMiddleware.Intent
