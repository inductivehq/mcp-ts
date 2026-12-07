import McpMiddlewareExpress.Triple.Response.Triples.Defs
import McpMiddlewareExpress.Spec.Effect

namespace McpMiddlewareExpress.Response
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev json.requires {σ : Type} {τ : Type}
    (_ : json.Pre _root_.McpMiddlewareExpress.Eff σ τ) : Prop := True

@[simp] abbrev json.ensures {σ : Type} {τ : Type}
    (p : json.Post _root_.McpMiddlewareExpress.Eff σ τ) : Prop :=
  p.eff = p.old.eff ++ [.json p.old.body]

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- Trusted Express `Response.json` effect contract: appends `.json body` to the recorded effect
trace. -/
abbrev json.spec : Prop :=
  ∀ (σ : Type) (τ : Type) (ResBody : Val → σ → IProp GF) (T : Val → τ → IProp GF)
    [∀ v m, Persistent (ResBody v m)] [∀ v m, Persistent (T v m)] effOwn,
    json.triple (GF := GF) _root_.McpMiddlewareExpress.Eff σ τ ResBody T effOwn json.requires json.ensures

end

end McpMiddlewareExpress.Response
