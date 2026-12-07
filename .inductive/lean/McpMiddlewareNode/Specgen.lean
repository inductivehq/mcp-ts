import McpMiddlewareNode.Spec.Effect
import McpMiddlewareNode.Spec.Intent.Boundaries
import McpMiddlewareNode.Spec.Intent.Predicates
import McpMiddlewareNode.Spec.ServerResponse.writeHead_2
import McpMiddlewareNode.Spec.Writable.end_2
import InductiveLean.TypeScript.Standard.JSON.stringify
import McpMiddlewareNode.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareNode.Triple.src.middleware.originValidation.Triples.Defs

/-! Specgen intent backing

[[backing]]
cardIds = ["01a24d84-0bff-7394-b4ae-e9f49dbc787a"] # framework-middleware-host-non-bypass
theorem = "McpMiddlewareNode.«the Node Host guard returns true only when valid and writes a 403 JSON-RPC error otherwise»"
module = "McpMiddlewareNode.Proof.Guarantees.NodeHostNonBypass"
explanation = "For any non-nullish Node IncomingMessage, hostHeaderValidation's returned guard passes the request (returning true with unchanged effect trace) only when the Host header passes validateHostHeader; whenever validation fails on a non-nullish ServerResponse, the guard writes writeHead 403 with JSON content type, calls end with the JSON-render of a JSON-RPC 2.0 error payload carrying code -32000 and id null, and returns false. Nullish req (or nullish res on rejection) throws before emitting HTTP response effects. Assumes UrlContract, NodeContract, and the effect contracts for ServerResponse.writeHead, Writable.end, and JSON.stringify."
proposition = "McpMiddlewareNode.Specgen.«the Node Host guard returns true only when valid and writes a 403 JSON-RPC error otherwise»"
files = [{ path = ".inductive/lean/McpMiddlewareNode/Proof/Guarantees/NodeHostNonBypass.lean", purpose = "Prove the Node Host guard recorded-effect non-bypass guarantee from generated specs." }]

[[backing]]
cardIds = ["01a24d84-0c02-70f6-afa2-888b028e1ded"] # framework-middleware-origin-non-bypass
theorem = "McpMiddlewareNode.«the Node Origin guard returns true only when valid and writes a 403 JSON-RPC error otherwise»"
module = "McpMiddlewareNode.Proof.Guarantees.NodeOriginNonBypass"
explanation = "For any non-nullish Node IncomingMessage, originValidation's returned guard passes the request (returning true with unchanged effect trace) when the Origin header passes validateOriginHeader; whenever validation fails on a non-nullish ServerResponse, the guard writes writeHead 403 with JSON content type, calls end with the JSON-render of a JSON-RPC 2.0 error payload carrying code -32000 and id null, and returns false. Nullish req (or nullish res on rejection) throws before emitting HTTP response effects. Assumes UrlContract, NodeContract, and the effect contracts for ServerResponse.writeHead, Writable.end, and JSON.stringify."
proposition = "McpMiddlewareNode.Specgen.«the Node Origin guard returns true only when valid and writes a 403 JSON-RPC error otherwise»"
files = [{ path = ".inductive/lean/McpMiddlewareNode/Proof/Guarantees/NodeOriginNonBypass.lean", purpose = "Prove the Node Origin guard recorded-effect non-bypass guarantee from generated specs." }]
-/

def McpMiddlewareNode.Specgen.«the Node Host guard returns true only when valid and writes a 403 JSON-RPC error otherwise» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpMiddlewareNode.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary)
    (nodeBoundary : McpMiddlewareNode.Intent.NodeBoundary)
    (effOwn : McpMiddlewareNode.Eff → Iris.IProp GF),
    McpMiddlewareNode.Intent.UrlContract (GF := GF) urlBoundary →
    McpMiddlewareNode.Intent.NodeContract (GF := GF) nodeBoundary →
    McpMiddlewareNode.ServerResponse.writeHead_2.spec (GF := GF) →
    McpMiddlewareNode.Writable.end_2.spec (GF := GF) →
    InductiveLean.TypeScript.Standard.JSON.stringify.spec (GF := GF) →
    McpMiddlewareNode.src.middleware.hostHeaderValidation.hostHeaderValidation.triple (GF := GF)
      McpMiddlewareNode.Eff effOwn .frozen
      (fun _ => True)
      (fun post => ∀ s₀ req res s₁ outcome, post.ret s₀ req res s₁ outcome →
        McpMiddlewareNode.Intent.nodeHostGuardRelation urlBoundary (nodeBoundary.hostHeader req)
          post.old.allowedHostnames s₀ req res s₁ outcome)
)

def McpMiddlewareNode.Specgen.«the Node Origin guard returns true only when valid and writes a 403 JSON-RPC error otherwise» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpMiddlewareNode.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary)
    (nodeBoundary : McpMiddlewareNode.Intent.NodeBoundary)
    (effOwn : McpMiddlewareNode.Eff → Iris.IProp GF),
    McpMiddlewareNode.Intent.UrlContract (GF := GF) urlBoundary →
    McpMiddlewareNode.Intent.NodeContract (GF := GF) nodeBoundary →
    McpMiddlewareNode.ServerResponse.writeHead_2.spec (GF := GF) →
    McpMiddlewareNode.Writable.end_2.spec (GF := GF) →
    InductiveLean.TypeScript.Standard.JSON.stringify.spec (GF := GF) →
    McpMiddlewareNode.src.middleware.originValidation.originValidation.triple (GF := GF)
      McpMiddlewareNode.Eff effOwn .frozen
      (fun _ => True)
      (fun post => ∀ s₀ req res s₁ outcome, post.ret s₀ req res s₁ outcome →
        McpMiddlewareNode.Intent.nodeOriginGuardRelation urlBoundary (nodeBoundary.originHeader req)
          post.old.allowedOriginHostnames s₀ req res s₁ outcome)
)
