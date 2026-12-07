import McpMiddlewareHono.Triple.URL.Triples.Defs
import McpMiddlewareHono.Triple.Context.Triples.Defs
import McpMiddlewareHono.Triple.HonoRequest.Triples.Defs
import McpMiddlewareHono.Spec.Intent.Predicates
import InductiveLean.Web

namespace McpMiddlewareHono.Intent
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript InductiveLean.Web

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF] [Impls]

/-- Trusted WHATWG URL boundary: the runtime's `new URL`, `URL.hostname` and `URL.protocol`
behave as the abstract parser `urlBoundary` says. `new URL` throws exactly when the parser rejects
the input. -/
def UrlContract (urlBoundary : UrlBoundary) : Prop :=
  McpMiddlewareHono.URL.new.triple (GF := GF) (fun _ => True)
    (fun post => urlBoundary.newEnsures post.old.input post.ret)
    (fun thrown => urlBoundary.newThrows thrown.old.input) ∧
  McpMiddlewareHono.URL.hostname.triple (GF := GF)
    (fun pre => urlBoundary.validUrl pre.self)
    (fun post => urlBoundary.hostnameEnsures post.old.self post.ret) ∧
  McpMiddlewareHono.URL.protocol.triple (GF := GF)
    (fun pre => urlBoundary.validUrl pre.self)
    (fun post => urlBoundary.protocolEnsures post.old.self post.ret)

/-- Trusted Hono context/request boundary: `Context.req` yields a non-nullish `HonoRequest`,
and `HonoRequest.header` reads a named request header. -/
structure HonoBoundary where
  contextReq : Val → Val
  requestHeader : Val → List UInt16 → Option (List UInt16)

/-- Reads the `name` header of `context` through `honoBoundary`. -/
def HonoBoundary.header (honoBoundary : HonoBoundary) (context : Val) (name : List UInt16) : Option (List UInt16) :=
  honoBoundary.requestHeader (honoBoundary.contextReq context) name

def HonoContract (honoBoundary : HonoBoundary) : Prop :=
  McpMiddlewareHono.Context.req.triple (GF := GF) Unit Unit Unit
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
    (fun _ => True)
    (fun post => post.ret = honoBoundary.contextReq post.old.self ∧ IsNonNullish post.ret) ∧
  McpMiddlewareHono.HonoRequest.header_2.triple (GF := GF) Unit Unit
    (fun _ _ => iprop(True)) (fun _ _ => iprop(True))
    (fun _ => True)
    (fun post => post.ret = honoBoundary.requestHeader post.old.self post.old.name)

end

end McpMiddlewareHono.Intent
