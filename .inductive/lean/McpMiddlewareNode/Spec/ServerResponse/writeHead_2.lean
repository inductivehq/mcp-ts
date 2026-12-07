import McpMiddlewareNode.Triple.ServerResponse.Triples.Defs

namespace McpMiddlewareNode.ServerResponse
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev writeHead_2.requires {σ : Type} (_ : writeHead_2.Pre σ) : Prop := True

@[simp] abbrev writeHead_2.ensures {σ : Type} (_ : writeHead_2.Post σ) : Prop := True

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- `ServerResponse.writeHead` has no body in the program, so nothing proves this spec. Every
theorem that reaches `ServerResponse.writeHead` takes it as a hypothesis. -/
abbrev writeHead_2.spec : Prop :=
  ∀ (σ : Type) (Request : Val → σ → IProp GF) [∀ v m, Persistent (Request v m)],
    writeHead_2.triple (GF := GF) σ Request writeHead_2.requires writeHead_2.ensures

end

end McpMiddlewareNode.ServerResponse
