import McpMiddlewareNode.Triple.ServerResponse.Triples.Defs
import McpMiddlewareNode.Spec.Effect

namespace McpMiddlewareNode.ServerResponse
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev writeHead_2.requires {σ : Type} (_ : writeHead_2.Pre _root_.McpMiddlewareNode.Eff σ) : Prop := True

@[simp] abbrev writeHead_2.ensures {σ : Type} (p : writeHead_2.Post _root_.McpMiddlewareNode.Eff σ) : Prop :=
  p.eff = p.old.eff ++ [.writeHead p.old.statusCode p.old.headers]

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- Trusted `ServerResponse.writeHead` effect contract: appends `.writeHead statusCode headers`
to the recorded effect trace. -/
abbrev writeHead_2.spec : Prop :=
  ∀ (σ : Type) (Request : Val → σ → IProp GF) [∀ v m, Persistent (Request v m)] effOwn,
    writeHead_2.triple (GF := GF) _root_.McpMiddlewareNode.Eff σ Request effOwn writeHead_2.requires writeHead_2.ensures

end

end McpMiddlewareNode.ServerResponse
