import McpMiddlewareHono.Spec.Effect
import McpMiddlewareHono.Spec.Intent.Boundaries
import McpMiddlewareHono.Spec.Intent.Predicates
import McpMiddlewareHono.Spec.Context.json_1
import McpMiddlewareHono.Triple.src.middleware.hostHeaderValidation.Triples.Defs
import McpMiddlewareHono.Triple.src.middleware.originValidation.Triples.Defs

/-! Specgen intent backing

[[backing]]
cardIds = ["01a24d84-0bff-7394-b4ae-e9f49dbc787a"] # framework-middleware-host-non-bypass
theorem = "McpMiddlewareHono.«the Hono Host middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise»"
module = "McpMiddlewareHono.Proof.Guarantees.HonoHostNonBypass"
explanation = "For any non-nullish Hono Context, hostHeaderValidation's returned async middleware calls and awaits next() only when the Host header passes validateHostHeader; whenever validation fails, it synchronously calls c.json(payload, 403) with a JSON-RPC 2.0 error payload carrying code -32000 and id null without calling next(). Nullish context rejects before emitting response effects. Assumes UrlContract, HonoContract, and Context.json_1."
proposition = "McpMiddlewareHono.Specgen.«the Hono Host middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise»"
files = [{ path = ".inductive/lean/McpMiddlewareHono/Proof/Guarantees/HonoHostNonBypass.lean", purpose = "Prove the Hono Host middleware recorded-effect non-bypass guarantee from generated specs." }]

[[backing]]
cardIds = ["01a24d84-0c02-70f6-afa2-888b028e1ded"] # framework-middleware-origin-non-bypass
theorem = "McpMiddlewareHono.«the Hono Origin middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise»"
module = "McpMiddlewareHono.Proof.Guarantees.HonoOriginNonBypass"
explanation = "For any non-nullish Hono Context, originValidation's returned async middleware calls and awaits next() when the Origin header passes validateOriginHeader; whenever validation fails, it synchronously calls c.json(payload, 403) with a JSON-RPC 2.0 error payload carrying code -32000 and id null without calling next(). Nullish context rejects before emitting response effects. Assumes UrlContract, HonoContract, and Context.json_1."
proposition = "McpMiddlewareHono.Specgen.«the Hono Origin middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise»"
files = [{ path = ".inductive/lean/McpMiddlewareHono/Proof/Guarantees/HonoOriginNonBypass.lean", purpose = "Prove the Hono Origin middleware recorded-effect non-bypass guarantee from generated specs." }]
-/

def McpMiddlewareHono.Specgen.«the Hono Host middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpMiddlewareHono.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary)
    (honoBoundary : McpMiddlewareHono.Intent.HonoBoundary)
    (effOwn : McpMiddlewareHono.Eff → Iris.IProp GF),
    McpMiddlewareHono.Intent.UrlContract (GF := GF) urlBoundary →
    McpMiddlewareHono.Intent.HonoContract (GF := GF) honoBoundary →
    McpMiddlewareHono.Context.json_1.spec (GF := GF) →
    ∀ I, McpMiddlewareHono.src.middleware.hostHeaderValidation.hostHeaderValidation.triple (GF := GF)
      McpMiddlewareHono.Eff effOwn I .frozen
      (fun _ => True)
      (fun post => ∀ s₀ c nextRel s₁ outcome, post.ret s₀ c nextRel s₁ outcome →
        McpMiddlewareHono.Intent.honoHostMiddlewareRelation urlBoundary (honoBoundary.header c (InductiveLean.utf16 "host"))
          post.old.allowedHostnames s₀ c nextRel s₁ outcome)
)

def McpMiddlewareHono.Specgen.«the Hono Origin middleware awaits next only when valid and returns a 403 JSON-RPC response otherwise» : Prop := (
  ∀ {hlc : Iris.HasLC} {GF : Iris.BundledGFunctors} [Iris.InductiveLang.InductiveLangGS hlc GF] [McpMiddlewareHono.Impls]
    (urlBoundary : InductiveLean.Web.UrlBoundary)
    (honoBoundary : McpMiddlewareHono.Intent.HonoBoundary)
    (effOwn : McpMiddlewareHono.Eff → Iris.IProp GF),
    McpMiddlewareHono.Intent.UrlContract (GF := GF) urlBoundary →
    McpMiddlewareHono.Intent.HonoContract (GF := GF) honoBoundary →
    McpMiddlewareHono.Context.json_1.spec (GF := GF) →
    ∀ I, McpMiddlewareHono.src.middleware.originValidation.originValidation.triple (GF := GF)
      McpMiddlewareHono.Eff effOwn I .frozen
      (fun _ => True)
      (fun post => ∀ s₀ c nextRel s₁ outcome, post.ret s₀ c nextRel s₁ outcome →
        McpMiddlewareHono.Intent.honoOriginMiddlewareRelation urlBoundary (honoBoundary.header c (InductiveLean.utf16 "origin"))
          post.old.allowedOriginHostnames s₀ c nextRel s₁ outcome)
)
