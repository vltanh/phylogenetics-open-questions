import BoundedDup.LCA

namespace BoundedDup

theorem counts_relation {α : Type*} (t : Tree α) : leafCount t = innerCount t + 1 := by
  induction t with
  | leaf a => rfl
  | fork l r il ir => simp only [leafCount, innerCount]; omega

theorem leafCount_positive {α : Type*} (t : Tree α) : 0 < leafCount t := by
  rw [counts_relation]
  omega

theorem anchor_mem_flatten {α : Type*} (b : Tree (Tree α)) (a : α)
    (h : CommonLabel a b) : a ∈ leaves (flatten b) := by
  induction b with
  | leaf t => exact h
  | fork l r il ir =>
    exact List.mem_append.mpr (Or.inl (il h.1))

theorem common_label_overlap_plan {α : Type*} (b : Tree (Tree α)) (a : α)
    (h : CommonLabel a b) : OverlapPlan b := by
  induction b with
  | leaf t => trivial
  | fork l r il ir =>
    exact ⟨il h.1, ir h.2, a, anchor_mem_flatten l a h.1,
      anchor_mem_flatten r a h.2⟩

/-- Objective identity for every species code, not only for an optimum. -/
theorem composition_cost {α : Type*} (b : Tree (Tree α)) (h : OverlapPlan b)
    (loc : α → Path) : cost loc (flatten b) = forestCost loc b + innerCount b := by
  induction b with
  | leaf t => simp [flatten, forestCost, leafSum, innerCount]
  | fork l r il ir =>
    rcases h with ⟨hl, hr, a, hal, har⟩
    have he := shared_label_forces_duplication loc (flatten l) (flatten r) a hal har
    simp only [flatten, cost, he, il hl, ir hr, forestCost, leafSum, innerCount]
    omega

theorem common_label_cost {α : Type*} (b : Tree (Tree α)) (a : α)
    (h : CommonLabel a b) (loc : α → Path) :
    cost loc (flatten b) = forestCost loc b + (leafCount b - 1) := by
  rw [composition_cost b (common_label_overlap_plan b a h) loc, counts_relation]
  simp

theorem flatten_leafCount {α : Type*} (b : Tree (Tree α)) :
    leafCount (flatten b) = leafSum leafCount b := by
  induction b with
  | leaf t => rfl
  | fork l r il ir => simp only [flatten, leafCount, leafSum, il, ir]

theorem flatten_copies {α : Type*} [DecidableEq α] (b : Tree (Tree α)) (a : α) :
    copies a (flatten b) = leafSum (copies a) b := by
  induction b with
  | leaf t => rfl
  | fork l r il ir => simp only [flatten, copies, leafSum, il, ir]

theorem leafSum_le {α : Type*} (b : Tree α) (f : α → ℕ) (k : ℕ)
    (h : All (fun a => f a ≤ k) b) : leafSum f b ≤ leafCount b * k := by
  induction b with
  | leaf a => simpa only [leafSum, leafCount, one_mul, All] using h
  | fork l r il ir =>
    calc
      leafSum f (.fork l r) ≤ leafCount l * k + leafCount r * k :=
        Nat.add_le_add (il h.1) (ir h.2)
      _ = leafCount (.fork l r) * k := by simp only [leafCount, Nat.add_mul]

theorem All_mono {α : Type*} (b : Tree α) {P Q : α → Prop}
    (h : All P b) (hpq : ∀ a, P a → Q a) : All Q b := by
  induction b with
  | leaf a => exact hpq a h
  | fork l r il ir => exact ⟨il h.1, ir h.2⟩

theorem multiplicity_bound {α : Type*} [DecidableEq α] (b : Tree (Tree α))
    (h : All Unique b) (a : α) : copies a (flatten b) ≤ leafCount b := by
  rw [flatten_copies]
  have hh := All_mono b h (fun t ht => ht a)
  simpa only [Nat.mul_one] using leafSum_le b (copies a) 1 hh

theorem five_tree_transfer {α : Type*} [DecidableEq α] (b : Tree (Tree α))
    (a : α) (ha : CommonLabel a b) (hu : All Unique b) (hf : leafCount b = 5)
    (loc : α → Path) :
    cost loc (flatten b) = forestCost loc b + 4 ∧
      ∀ x, copies x (flatten b) ≤ 5 := by
  constructor
  · simpa only [hf] using common_label_cost b a ha loc
  · intro x
    simpa only [hf] using multiplicity_bound b hu x

end BoundedDup
