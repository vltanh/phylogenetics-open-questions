module

public import SevenNode.Model

@[expose] public section

namespace SevenNode

open Finset
open scoped Classical

theorem column_table (shape : Shape) :
    Function.Injective (column shape) ∧
      Set.range (column shape) = Set.range (rawColumn shape) := by
  sorry

theorem binary_parent_structure :
    (∀ i : Fin 18, largerParents i < i.succ) ∧
    ∀ v : Fin 19,
      (univ.filter (fun i : Fin 18 => largerParents i = v)).card =
        if v.val < 9 then 2 else 0 := by
  sorry

theorem larger_fiber :
    largerFiber = {(C, A, A), (B, B, B)} := by
  sorry

theorem larger_no_quadratic_basis :
    ¬ ∃ G : Set LargerPoly, G ⊆ degreeAtMostTwo ∧ Ideal.span G = largerIdeal := by
  sorry

end SevenNode
