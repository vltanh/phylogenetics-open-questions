module

public import SevenNode.Model

@[expose] public section

open Finset
open scoped BigOperators

namespace SevenNode

def witnessA : LargerState := fun _ => 0
def witnessB : LargerState := ![1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
def witnessC : LargerState := ![1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

theorem binary_witness_columns :
    largerColumn witnessA = A ∧ largerColumn witnessB = B ∧ largerColumn witnessC = C := by
  decide

theorem binary_parent_structure :
    (∀ i : Fin 18, largerParents i < i.succ) ∧
    ∀ v : Fin 19,
      (univ.filter (fun i : Fin 18 => largerParents i = v)).card =
        if v.val < 9 then 2 else 0 := by
  decide

theorem binary_witness_fiber_members :
    (C, A, A) ∈ largerFiber ∧ (B, B, B) ∈ largerFiber := by
  obtain ⟨hA, hB, hC⟩ := binary_witness_columns
  have ha : A ∈ Set.range largerColumn := ⟨witnessA, hA⟩
  have hb : B ∈ Set.range largerColumn := ⟨witnessB, hB⟩
  have hc : C ∈ Set.range largerColumn := ⟨witnessC, hC⟩
  exact ⟨⟨hc, ha, ha, by decide, by decide, by decide⟩,
    ⟨hb, hb, hb, by decide, by decide, by decide⟩⟩

end SevenNode
