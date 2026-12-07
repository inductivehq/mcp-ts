import McpMiddlewareNode.Triple.URL.Triples.Defs
import McpMiddlewareNode.Triple.IncomingHttpHeaders.Triples.Defs
import McpMiddlewareNode.Triple.IncomingMessage.Triples.Defs
import McpMiddlewareNode.Spec.Intent.Predicates
import InductiveLean.Web

namespace McpMiddlewareNode.Intent
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript InductiveLean.Web

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF] [Impls]

/-- Trusted WHATWG URL boundary: the runtime's `new URL`, `URL.hostname` and `URL.protocol`
behave as the abstract parser `urlBoundary` says. `new URL` throws exactly when the parser rejects
the input. -/
def UrlContract (urlBoundary : UrlBoundary) : Prop :=
  McpMiddlewareNode.URL.new.triple (GF := GF) (fun _ => True)
    (fun post => urlBoundary.newEnsures post.old.input post.ret)
    (fun thrown => urlBoundary.newThrows thrown.old.input) ∧
  McpMiddlewareNode.URL.hostname.triple (GF := GF)
    (fun pre => urlBoundary.validUrl pre.self)
    (fun post => urlBoundary.hostnameEnsures post.old.self post.ret) ∧
  McpMiddlewareNode.URL.protocol.triple (GF := GF)
    (fun pre => urlBoundary.validUrl pre.self)
    (fun post => urlBoundary.protocolEnsures post.old.self post.ret)

/-- Trusted Node HTTP request-header boundary: `IncomingMessage.headers` yields a non-nullish
headers object, and `IncomingHttpHeaders.host` / `IncomingHttpHeaders.origin` extract the
corresponding header string when present. -/
structure NodeBoundary where
  requestHeaders : Val → Val
  headerHost : Val → Option (List UInt16)
  headerOrigin : Val → Option (List UInt16)

/-- Reads the `Host` header of `request` through `nodeBoundary`. -/
def NodeBoundary.hostHeader (nodeBoundary : NodeBoundary) (request : Val) : Option (List UInt16) :=
  nodeBoundary.headerHost (nodeBoundary.requestHeaders request)

/-- Reads the `Origin` header of `request` through `nodeBoundary`. -/
def NodeBoundary.originHeader (nodeBoundary : NodeBoundary) (request : Val) : Option (List UInt16) :=
  nodeBoundary.headerOrigin (nodeBoundary.requestHeaders request)

def NodeContract (nodeBoundary : NodeBoundary) : Prop :=
  McpMiddlewareNode.IncomingMessage.headers.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = nodeBoundary.requestHeaders post.old.self ∧ IsNonNullish post.ret) ∧
  McpMiddlewareNode.IncomingHttpHeaders.host.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = nodeBoundary.headerHost post.old.self) ∧
  McpMiddlewareNode.IncomingHttpHeaders.origin.triple (GF := GF) (fun _ => True)
    (fun post => post.ret = nodeBoundary.headerOrigin post.old.self)

end

end McpMiddlewareNode.Intent
