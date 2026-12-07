import McpMiddlewareHono.Triple.HonoRequest.Triples.Defs

namespace McpMiddlewareHono.HonoRequest
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev header_2.requires {σ : Type} {τ : Type} (_ : header_2.Pre σ τ) : Prop := True

@[simp] abbrev header_2.ensures {σ : Type} {τ : Type} (_ : header_2.Post σ τ) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `HonoRequest.header` has no body in the program, so nothing proves this spec. Every theorem that
reaches `HonoRequest.header` takes it as a hypothesis. -/
abbrev header_2.spec : Prop :=
  ∀ (σ : Type) (τ : Type) (P : Val → σ → IProp GF) (I : Val → τ → IProp GF)
    [∀ v m, Persistent (P v m)] [∀ v m, Persistent (I v m)],
    header_2.triple (GF := GF) σ τ P I header_2.requires header_2.ensures

end

end McpMiddlewareHono.HonoRequest
