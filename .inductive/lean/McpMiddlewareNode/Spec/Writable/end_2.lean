import McpMiddlewareNode.Triple.Writable.Triples.Defs
import McpMiddlewareNode.Spec.Effect

namespace McpMiddlewareNode.Writable
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev end_2.requires (_ : end_2.Pre _root_.McpMiddlewareNode.Eff) : Prop := True

@[simp] abbrev end_2.ensures (p : end_2.Post _root_.McpMiddlewareNode.Eff) : Prop :=
  p.eff = p.old.eff ++ [.endBody p.old.chunk]

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- Trusted `Writable.end` effect contract: appends `.endBody chunk` to the recorded effect trace. -/
abbrev end_2.spec : Prop :=
  ∀ effOwn, end_2.triple (GF := GF) _root_.McpMiddlewareNode.Eff effOwn end_2.requires end_2.ensures

end

end McpMiddlewareNode.Writable
