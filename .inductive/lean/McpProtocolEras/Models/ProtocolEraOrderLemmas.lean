import InductiveLean.Lang.Semantics
import McpProtocolEras.Models.ProtocolEraOrder

namespace McpProtocolEras.Models

open Iris.InductiveLang

/-- The interpreter's UTF-16 comparison is the lexicographic order on code unit lists. -/
theorem utf16Lt_eq_decide (left right : List UInt16) :
    utf16Lt left right = decide (left < right) := by
  induction left generalizing right with
  | nil => cases right <;> simp
  | cons headLeft tailLeft hRest =>
    cases right with
    | nil => simp
    | cons headRight tailRight =>
      rw [utf16Lt_cons_cons, hRest]
      simp only [List.cons_lt_cons_iff]
      by_cases hLess : headLeft < headRight
      · simp [hLess]
      · by_cases hGreater : headRight < headLeft
        · have hNotEqual : ¬ headLeft = headRight := fun hEqual => by
            subst hEqual; exact hLess hGreater
          simp [hLess, hGreater, hNotEqual]
        · have hEqual : headLeft = headRight := by
            apply UInt16.toNat_inj.mp
            have hLeft : ¬ headLeft.toNat < headRight.toNat :=
              fun hBelow => hLess (UInt16.lt_iff_toNat_lt.mpr hBelow)
            have hRight : ¬ headRight.toNat < headLeft.toNat :=
              fun hBelow => hGreater (UInt16.lt_iff_toNat_lt.mpr hBelow)
            omega
          subst hEqual
          simp [UInt16.lt_irrefl]

end McpProtocolEras.Models
