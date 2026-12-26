module
public import SparseQuest.Maximal

@[expose] public noncomputable section
namespace SparseQuest
open Finset

theorem cross_conflict {α : Type*} [DecidableEq α] (V : Finset α)
    (r : α) (T U : Finset (Split α)) (inV : r ∈ V) (enough : 4 ≤ V.card)
    (treeT : BinarySystem V r T) (treeU : BinarySystem V r U) (diff : U ≠ T) :
    ∃ A ∈ T, ∃ B ∈ U, Conflict A B := by
  by_contra! h
  have comp : CompatibleSet (T ∪ U) := by
    intro A ha B hb
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact treeT.2.1 A ha B hb
    · exact h A ha B hb
    · exact fun c => h B hb A ha ⟨c.2.1, c.1, by rw [inter_comm]; exact c.2.2⟩
    · exact treeU.2.1 A ha B hb
  have eq := binaryMaximal V r T (T ∪ U) inV enough treeT subset_union_left comp
    (by
      intro A ha
      rcases mem_union.mp ha with ha | ha
      · exact treeT.1 A ha
      · exact treeU.1 A ha)
  have sub : U ⊆ T := eq ▸ (show U ⊆ T ∪ U from subset_union_right)
  exact diff (eq_of_subset_of_card_le sub (by rw [treeU.2.2, treeT.2.2]))

end SparseQuest
