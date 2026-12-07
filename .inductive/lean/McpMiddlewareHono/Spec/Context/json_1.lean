import McpMiddlewareHono.Triple.Context.Triples.Defs

namespace McpMiddlewareHono.Context
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev json_1.requires {σ : Type} {τ : Type} (_ : json_1.Pre σ τ) : Prop := True

@[simp] abbrev json_1.ensures {σ : Type} {τ : Type} (_ : json_1.Post σ τ) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Context.json` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Context.json` takes it as a hypothesis. -/
abbrev json_1.spec : Prop :=
  ∀ (σ : Type) (τ : Type) (T : Val → σ → IProp GF) (U : Val → τ → IProp GF)
    [∀ v m, Persistent (T v m)] [∀ v m, Persistent (U v m)],
    json_1.triple (GF := GF) σ τ T U json_1.requires json_1.ensures

end

end McpMiddlewareHono.Context
