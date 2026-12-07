import McpMiddlewareExpress.Triple.Response.Triples.Defs
import McpMiddlewareExpress.Spec.Effect

namespace McpMiddlewareExpress.Response
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev status.requires {σ : Type} {τ : Type} {υ : Type}
    (_ : status.Pre _root_.McpMiddlewareExpress.Eff σ τ υ) : Prop := True

@[simp] abbrev status.ensures {σ : Type} {τ : Type} {υ : Type}
    (statusCodeOf : υ → Option Int)
    (p : status.Post _root_.McpMiddlewareExpress.Eff σ τ υ) : Prop :=
  (∀ code, statusCodeOf p.old.code = some code → p.eff = p.old.eff ++ [.status code]) ∧
  p.ret ≠ il_val(null) ∧ p.ret ≠ il_val(undefined)

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- Trusted Express `Response.status` effect contract: whenever `StatusCode` guarantees an integer
status code, appends `.status code` and returns a non-nullish `Response` receiver for chaining. -/
abbrev status.spec : Prop :=
  ∀ (σ : Type) (τ : Type) (υ : Type) (ResBody : Val → σ → IProp GF) (LocalsObj : Val → τ → IProp GF)
    (StatusCode : Val → υ → IProp GF) [∀ v m, Persistent (ResBody v m)]
    [∀ v m, Persistent (LocalsObj v m)] [∀ v m, Persistent (StatusCode v m)] effOwn
    (statusCodeOf : υ → Option Int),
    (∀ v m n, statusCodeOf m = some n → StatusCode v m ⊢ ⌜v = il_val(#(.int n))⌝) →
    status.triple (GF := GF) _root_.McpMiddlewareExpress.Eff σ τ υ ResBody LocalsObj StatusCode effOwn
      status.requires (status.ensures statusCodeOf)

end

end McpMiddlewareExpress.Response
