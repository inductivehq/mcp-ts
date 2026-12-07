import McpMiddlewareExpress.Triple.URL.Triples.Defs
import McpMiddlewareExpress.Triple.IncomingHttpHeaders.Triples.Defs
import McpMiddlewareExpress.Triple.IncomingMessage.Triples.Defs
import McpMiddlewareExpress.Spec.Intent.Predicates
import InductiveLean.Web

namespace McpMiddlewareExpress.Intent
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript InductiveLean.Web

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF] [Impls]

/-- Trusted WHATWG URL boundary: the runtime's `new URL`, `URL.hostname` and `URL.protocol`
behave as the abstract parser `urlBoundary` says. `new URL` throws exactly when the parser rejects
the input. -/
def UrlContract (urlBoundary : UrlBoundary) : Prop :=
  McpMiddlewareExpress.URL.new.triple (GF := GF) (fun _ => True)
    (fun post => urlBoundary.newEnsures post.old.input post.ret)
    (fun thrown => urlBoundary.newThrows thrown.old.input) ∧
  McpMiddlewareExpress.URL.hostname.triple (GF := GF)
    (fun pre => urlBoundary.validUrl pre.self)
    (fun post => urlBoundary.hostnameEnsures post.old.self post.ret) ∧
  McpMiddlewareExpress.URL.protocol.triple (GF := GF)
    (fun pre => urlBoundary.validUrl pre.self)
    (fun post => urlBoundary.protocolEnsures post.old.self post.ret)

/-- Trusted Express request-header boundary: `IncomingMessage.headers` yields a non-nullish
headers object, and `IncomingHttpHeaders.host` / `IncomingHttpHeaders.origin` extract the
corresponding header string when present. -/
structure ExpressBoundary where
  requestHeaders : Val → Val
  headerHost : Val → Option (List UInt16)
  headerOrigin : Val → Option (List UInt16)

/-- Reads the `Host` header of `request` through `expressBoundary`. -/
def ExpressBoundary.hostHeader (expressBoundary : ExpressBoundary) (request : Val) : Option (List UInt16) :=
  expressBoundary.headerHost (expressBoundary.requestHeaders request)

/-- Reads the `Origin` header of `request` through `expressBoundary`. -/
def ExpressBoundary.originHeader (expressBoundary : ExpressBoundary) (request : Val) : Option (List UInt16) :=
  expressBoundary.headerOrigin (expressBoundary.requestHeaders request)

def ExpressContract (expressBoundary : ExpressBoundary) : Prop :=
  McpMiddlewareExpress.IncomingMessage.headers.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = expressBoundary.requestHeaders post.old.self ∧ IsNonNullish post.ret) ∧
  McpMiddlewareExpress.IncomingHttpHeaders.host.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = expressBoundary.headerHost post.old.self) ∧
  McpMiddlewareExpress.IncomingHttpHeaders.origin.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = expressBoundary.headerOrigin post.old.self)

end

end McpMiddlewareExpress.Intent
