import McpMiddlewareHono.Triple.Context.Triples.Defs
import McpMiddlewareHono.Spec.Effect

namespace McpMiddlewareHono.Context
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev json_1.requires {σ : Type} {τ : Type}
    (_ : json_1.Pre _root_.McpMiddlewareHono.Eff σ τ) : Prop := True

@[simp] abbrev json_1.ensures {σ : Type} {τ : Type}
    (p : json_1.Post _root_.McpMiddlewareHono.Eff σ τ) : Prop :=
  p.eff = p.old.eff ++ [.json p.old.object p.old.status]

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- Trusted Hono `Context.json` effect contract: appends `.json object status` to the recorded
effect trace. -/
abbrev json_1.spec : Prop :=
  ∀ (σ : Type) (τ : Type) (T : Val → σ → IProp GF) (U : Val → τ → IProp GF)
    [∀ v m, Persistent (T v m)] [∀ v m, Persistent (U v m)] effOwn,
    json_1.triple (GF := GF) _root_.McpMiddlewareHono.Eff σ τ T U effOwn json_1.requires
      json_1.ensures

end

end McpMiddlewareHono.Context
