import McpServerMiddleware.TypeLemmas

namespace McpServerMiddleware.Models
open Iris Iris.InductiveLang Iris.BI Iris.ProgramLogic InductiveLean InductiveLean.TypeScript

section
variable {hlc : HasLC} {GF : BundledGFunctors} [InductiveLangGS hlc GF]
local bi (IProp GF)

/-- A cell that holds undefined is a cell that holds the model `none`. -/
theorem cell_undefined_toNone (location : Loc) (fraction : DFrac) :
    (location ↦{fraction} some il_val(undefined)) ⊢
      (location ↦{fraction} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x)))
        (none : Option (List UInt16)))) := by
  iintro H
  simp only [optionVal_none, optionVal_some]
  iexact H

/-- A cell that holds a string is a cell that holds the model `some` of it. -/
theorem cell_string_toSome (location : Loc) (fraction : DFrac) (text : List UInt16) :
    (location ↦{fraction} some il_val(#(.str16 text))) ⊢
      (location ↦{fraction} some (optionVal il_val(undefined) (fun x => il_val(#(.str16 x)))
        (some text))) := by
  iintro H
  simp only [optionVal_none, optionVal_some]
  iexact H

end

end McpServerMiddleware.Models
