import McpMiddlewareExpress.Triple.NextFunction.Triples.Defs
import McpMiddlewareExpress.Spec.Effect

namespace McpMiddlewareExpress.NextFunction
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

@[simp] abbrev call_1.requires (_ : call_1.Pre _root_.McpMiddlewareExpress.Eff) : Prop := True

@[simp] abbrev call_1.ensures (p : call_1.Post _root_.McpMiddlewareExpress.Eff) : Prop :=
  p.eff = p.old.eff ++ [.nextCalled]

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
variable [Impls]
local bi (IProp GF)

/-- Trusted Express `NextFunction` invocation contract: appends `.nextCalled` to the recorded
effect trace. -/
abbrev call_1.spec : Prop :=
  ∀ effOwn, call_1.triple (GF := GF) _root_.McpMiddlewareExpress.Eff effOwn call_1.requires call_1.ensures

end

end McpMiddlewareExpress.NextFunction
