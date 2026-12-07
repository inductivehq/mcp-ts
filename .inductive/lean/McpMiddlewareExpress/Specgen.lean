import McpMiddlewareExpress.Spec.Effect
import McpMiddlewareExpress.Spec.Intent.Boundaries
import McpMiddlewareExpress.Spec.Intent.Predicates
import McpMiddlewareExpress.Spec.Response.status
import McpMiddlewareExpress.Spec.Response.json
import McpMiddlewareExpress.Spec.NextFunction.call_1
import McpMiddlewareExpress.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareExpress.Triple.src.middleware.originValidation.Triples.Defs

/-! Specgen intent backing

[[backing]]
cardIds = ["01a24d84-0bff-7394-b4ae-e9f49dbc787a"] # framework-middleware-host-non-bypass
theorem = "McpMiddlewareExpress.«the Express Host middleware calls next only when valid and answers 403 JSON-RPC otherwise»"
module = "McpMiddlewareExpress.Proof.Guarantees.ExpressHostNonBypass"
explanation = "For any non-nullish Express Request, hostHeaderValidation's returned middleware invokes next() once (appending nextCalled) only when the Host header passes validateHostHeader; whenever validation fails on a non-nullish Response, it appends status 403 and json with a JSON-RPC 2.0 error payload carrying code -32000 and id null without calling next(). Nullish req (or nullish res on rejection) throws before emitting effects. Assumes UrlContract, ExpressContract, and the effect contracts for Response.status, Response.json, and NextFunction."
proposition = "McpMiddlewareExpress.Specgen.«the Express Host middleware calls next only when valid and answers 403 JSON-RPC otherwise»"
files = [{ path = ".inductive/lean/McpMiddlewareExpress/Proof/Guarantees/ExpressHostNonBypass.lean", purpose = "Prove the Express Host middleware recorded-effect non-bypass guarantee from generated specs." }]

[[backing]]
cardIds = ["01a24d84-0c02-70f6-afa2-888b028e1ded"] # framework-middleware-origin-non-bypass
theorem = "McpMiddlewareExpress.«the Express Origin middleware calls next only when valid and answers 403 JSON-RPC otherwise»"
module = "McpMiddlewareExpress.Proof.Guarantees.ExpressOriginNonBypass"
explanation = "For any non-nullish Express Request, originValidation's returned middleware invokes next() once (appending nextCalled) when the Origin header passes validateOriginHeader; whenever validation fails on a non-nullish Response, it appends status 403 and json with a JSON-RPC 2.0 error payload carrying code -32000 and id null without calling next(). Nullish req (or nullish res on rejection) throws before emitting effects. Assumes UrlContract, ExpressContract, and the effect contracts for Response.status, Response.json, and NextFunction."
proposition = "McpMiddlewareExpress.Specgen.«the Express Origin middleware calls next only when valid and answers 403 JSON-RPC otherwise»"
files = [{ path = ".inductive/lean/McpMiddlewareExpress/Proof/Guarantees/ExpressOriginNonBypass.lean", purpose = "Prove the Express Origin middleware recorded-effect non-bypass guarantee from generated specs." }]
-/

def McpMiddlewareExpress.Specgen.«the Express Host middleware calls next only when valid and answers 403 JSON-RPC otherwise» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpMiddlewareExpress.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary)
    (expressBoundary : McpMiddlewareExpress.Intent.ExpressBoundary)
    (effOwn : McpMiddlewareExpress.Eff → Iris.IProp GF),
    McpMiddlewareExpress.Intent.UrlContract (GF := GF) urlBoundary →
    McpMiddlewareExpress.Intent.ExpressContract (GF := GF) expressBoundary →
    McpMiddlewareExpress.Response.json.spec (GF := GF) →
    McpMiddlewareExpress.Response.status.spec (GF := GF) →
    McpMiddlewareExpress.NextFunction.call_1.spec (GF := GF) →
    McpMiddlewareExpress.src.middleware.hostHeaderValidation.hostHeaderValidation.triple (GF := GF)
      McpMiddlewareExpress.Eff effOwn .frozen
      (fun _ => True)
      (fun post => ∀ s₀ req res next s₁ outcome, post.ret s₀ req res next s₁ outcome →
        McpMiddlewareExpress.Intent.expressHostMiddlewareRelation urlBoundary (expressBoundary.hostHeader req)
          post.old.allowedHostnames s₀ req res next s₁ outcome)
)

def McpMiddlewareExpress.Specgen.«the Express Origin middleware calls next only when valid and answers 403 JSON-RPC otherwise» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpMiddlewareExpress.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary)
    (expressBoundary : McpMiddlewareExpress.Intent.ExpressBoundary)
    (effOwn : McpMiddlewareExpress.Eff → Iris.IProp GF),
    McpMiddlewareExpress.Intent.UrlContract (GF := GF) urlBoundary →
    McpMiddlewareExpress.Intent.ExpressContract (GF := GF) expressBoundary →
    McpMiddlewareExpress.Response.json.spec (GF := GF) →
    McpMiddlewareExpress.Response.status.spec (GF := GF) →
    McpMiddlewareExpress.NextFunction.call_1.spec (GF := GF) →
    McpMiddlewareExpress.src.middleware.originValidation.originValidation.triple (GF := GF)
      McpMiddlewareExpress.Eff effOwn .frozen
      (fun _ => True)
      (fun post => ∀ s₀ req res next s₁ outcome, post.ret s₀ req res next s₁ outcome →
        McpMiddlewareExpress.Intent.expressOriginMiddlewareRelation urlBoundary (expressBoundary.originHeader req)
          post.old.allowedOriginHostnames s₀ req res next s₁ outcome)
)
