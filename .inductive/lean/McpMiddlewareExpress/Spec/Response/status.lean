import McpMiddlewareExpress.Triple.Response.Triples.Defs

namespace McpMiddlewareExpress.Response
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev status.requires {σ : Type} {τ : Type} {υ : Type} (_ : status.Pre σ τ υ) : Prop := True

@[simp] abbrev status.ensures {σ : Type} {τ : Type} {υ : Type} (_ : status.Post σ τ υ) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `Response.status` has no body in the program, so nothing proves this spec. Every theorem that
reaches `Response.status` takes it as a hypothesis. -/
abbrev status.spec : Prop :=
  ∀ (σ : Type) (τ : Type) (υ : Type) (ResBody : Val → σ → IProp GF) (LocalsObj : Val → τ → IProp GF)
    (StatusCode : Val → υ → IProp GF) [∀ v m, Persistent (ResBody v m)]
    [∀ v m, Persistent (LocalsObj v m)] [∀ v m, Persistent (StatusCode v m)],
    status.triple (GF := GF) σ τ υ ResBody LocalsObj StatusCode status.requires status.ensures

end

end McpMiddlewareExpress.Response
