import MissingSeparators.Matrix

namespace MissingSeparators

variable {q r : ℕ}

theorem completed_completes (q r : ℕ) : Completes (matrix q r) (completed q r) := by
  intro x c b h
  rcases x with e | z <;> rcases c with c | j
  · by_cases hc : c = edgeStart e ∨ c = edgeEnd e
    · simpa [matrix, completed, hc] using h
    · simp [matrix, hc] at h
  · simpa [matrix, completed] using h
  · simpa [matrix, completed] using h
  · by_cases hj : j.val < z.val <;> simpa [matrix, completed, hj] using h

theorem parent_depth_decreases (v : TreeNode q r) (hv : v ≠ .root) :
    depth (parent v) < depth v := by
  cases v with
  | root => exact False.elim (hv rfl)
  | core => simp [parent, depth]
  | marker j =>
    by_cases hj : j.val = 0
    · simp [parent, depth, hj]
    · simp only [parent, hj, dite_false, depth]
      omega
  | leaf x =>
    rcases x with e | z
    · simp [parent, depth]
    · by_cases hz : z.val = 0
      · simp [parent, depth, hz]
      · simp only [parent, hz, dite_false, depth]
        omega

theorem leaf_has_no_children (v : TreeNode q r) (x : Taxon q r) :
    parent v ≠ .leaf x := by
  cases v with
  | root => simp [parent]
  | core => simp [parent]
  | marker j =>
    by_cases hj : j.val = 0 <;> simp [parent, hj]
  | leaf y =>
    rcases y with e | z
    · simp [parent]
    · by_cases hz : z.val = 0 <;> simp [parent, hz]

theorem internal_has_child (hq : 0 < q) (v : TreeNode q r)
    (hv : ∀ x : Taxon q r, v ≠ .leaf x) :
    ∃ w : TreeNode q r, w ≠ v ∧ parent w = v := by
  cases v with
  | root =>
    refine ⟨.leaf (.inr ⟨0, by omega⟩), by simp, ?_⟩
    simp [parent]
  | core =>
    exact ⟨.leaf (.inl (⟨0, hq⟩, .first)), by simp, rfl⟩
  | marker j =>
    refine ⟨.leaf (.inr ⟨j.val + 1, by have := j.isLt; omega⟩), by simp, ?_⟩
    simp [parent]
  | leaf x => exact False.elim (hv x rfl)

theorem unique_change (v : TreeNode q r) (c : Character q r) :
    nodeState v c ≠ nodeState (parent v) c ↔ v = mutation c := by
  rcases c with c | j
  · cases v with
    | root => simp [nodeState, parent, mutation]
    | core => simp [nodeState, parent, mutation]
    | marker k =>
      by_cases hk : k.val = 0 <;> simp [nodeState, parent, mutation, hk]
    | leaf x =>
      rcases x with e | z
      · simp [nodeState, parent, completed, mutation]
      · by_cases hz : z.val = 0 <;> simp [nodeState, parent, completed, mutation, hz]
  · cases v with
    | root => simp [nodeState, parent, mutation]
    | core => simp [nodeState, parent, mutation]
    | marker k =>
      by_cases hk : k.val = 0
      · simp [nodeState, parent, mutation, hk, Fin.ext_iff] <;> omega
      · by_cases h₁ : j.val ≤ k.val <;> by_cases h₂ : j.val ≤ k.val - 1 <;>
          simp [nodeState, parent, mutation, hk, h₁, h₂, Fin.ext_iff] <;> omega
    | leaf x =>
      rcases x with e | z
      · simp [nodeState, parent, completed, mutation]
      · by_cases hz : z.val = 0
        · simp [nodeState, parent, completed, mutation, hz]
        · have he : j.val < z.val ↔ j.val ≤ z.val - 1 := by omega
          simp [nodeState, parent, completed, mutation, hz, he]

theorem tree_realizes (hq : 0 < q) (r : ℕ) : TreeRealizes q r := by
  refine ⟨rfl, parent_depth_decreases, leaf_has_no_children,
    internal_has_child hq, ?_, ?_, unique_change⟩
  · intro c; rfl
  · intro x c; rfl

end MissingSeparators
