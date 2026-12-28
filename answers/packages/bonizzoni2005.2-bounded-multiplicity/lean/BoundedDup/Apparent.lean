import BoundedDup.Unique

namespace BoundedDup

theorem apparent_of_shared {α : Type*} [DecidableEq α] (l r : Tree α) (a : α)
    (hl : a ∈ leaves l) (hr : a ∈ leaves r) : apparentEvent l r = 1 := by
  have hh : ((leaves l).toFinset ∩ (leaves r).toFinset).Nonempty := by
    exact ⟨a, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hl, List.mem_toFinset.mpr hr⟩⟩
  simp only [apparentEvent, if_pos hh]

theorem unique_apparent_zero {α : Type*} [DecidableEq α] (t : Tree α)
    (h : Unique t) : apparentCount t = 0 := by
  induction t with
  | leaf a => rfl
  | fork l r il ir =>
    obtain ⟨hl, hr, hdisj⟩ := unique_children l r h
    have hempty : ¬((leaves l).toFinset ∩ (leaves r).toFinset).Nonempty := by
      rintro ⟨a, ha⟩
      obtain ⟨hal, har⟩ := Finset.mem_inter.mp ha
      exact hdisj a (List.mem_toFinset.mp hal) (List.mem_toFinset.mp har)
    simp only [apparentCount, il hl, ir hr, apparentEvent, if_neg hempty, Nat.add_zero]

theorem composition_apparent {α : Type*} [DecidableEq α] (b : Tree (Tree α))
    (h : OverlapPlan b) :
    apparentCount (flatten b) = leafSum apparentCount b + innerCount b := by
  induction b with
  | leaf t => simp only [flatten, leafSum, innerCount, Nat.add_zero]
  | fork l r il ir =>
    rcases h with ⟨hl, hr, a, hal, har⟩
    have he := apparent_of_shared (flatten l) (flatten r) a hal har
    simp only [flatten, apparentCount, he, il hl, ir hr, leafSum, innerCount]
    omega

theorem unique_forest_apparent_zero {α : Type*} [DecidableEq α]
    (b : Tree (Tree α)) (h : All Unique b) : leafSum apparentCount b = 0 := by
  induction b with
  | leaf t => exact unique_apparent_zero t h
  | fork l r il ir => simp only [leafSum, il h.1, ir h.2, Nat.add_zero]

theorem five_tree_apparent {α : Type*} [DecidableEq α] (b : Tree (Tree α))
    (a : α) (ha : CommonLabel a b) (hu : All Unique b) (hf : leafCount b = 5) :
    apparentCount (flatten b) = 4 := by
  rw [composition_apparent b (common_label_overlap_plan b a ha),
    unique_forest_apparent_zero b hu, Nat.zero_add]
  have := counts_relation b
  omega

end BoundedDup
