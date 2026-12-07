import McpMiddlewareExpress.Triple.Response.Triples.Defs

namespace McpMiddlewareExpress.Response
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev json.requires {σ : Type} {τ : Type} (_ : json.Pre σ τ) : Prop := True

@[simp] abbrev json.ensures {σ : Type} {τ : Type} (_ : json.Post σ τ) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Response.json` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Response.json` takes it as a hypothesis. -/
abbrev json.spec : Prop :=
  ∀ (σ : Type) (τ : Type) (ResBody : Val → σ → IProp GF) (T : Val → τ → IProp GF)
    [∀ v m, Persistent (ResBody v m)] [∀ v m, Persistent (T v m)],
    json.triple (GF := GF) σ τ ResBody T json.requires json.ensures

end

end McpMiddlewareExpress.Response
