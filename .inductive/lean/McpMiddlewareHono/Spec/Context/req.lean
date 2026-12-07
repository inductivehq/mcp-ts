import McpMiddlewareHono.Triple.Context.Triples.Defs

namespace McpMiddlewareHono.Context
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev req.requires {σ : Type} {τ : Type} {υ : Type} (_ : req.Pre σ τ υ) : Prop := True

@[simp] abbrev req.ensures {σ : Type} {τ : Type} {υ : Type} (_ : req.Post σ τ υ) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Context.req` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Context.req` takes it as a hypothesis. -/
abbrev req.spec : Prop :=
  ∀ (σ : Type) (τ : Type) (υ : Type) (E : Val → σ → IProp GF) (P : Val → τ → IProp GF)
    (I : Val → υ → IProp GF) [∀ v m, Persistent (E v m)] [∀ v m, Persistent (P v m)]
    [∀ v m, Persistent (I v m)],
    req.triple (GF := GF) σ τ υ E P I req.requires req.ensures

end

end McpMiddlewareHono.Context
