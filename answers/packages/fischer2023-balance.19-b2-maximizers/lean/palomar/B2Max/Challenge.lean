module

public import B2Max.Defs

public noncomputable section
namespace B2MaxChallenge
open B2Max

theorem valid_leaves_pos (b : Bool) : ∀ t, valid b t → 0 < leaves t := by
  sorry

theorem denom_length : ∀ t, (denoms t).length = leaves t := by
  sorry

theorem valid_denoms_pos (b : Bool) : ∀ t, valid b t → ∀ a ∈ denoms t, 0 < a := by
  sorry

theorem probability_total (b : Bool) : ∀ t, valid b t → probabilityMass (denoms t) = 1 := by
  sorry

theorem entropy_ceiling (binary : Bool) (t : Tree) (ht : valid binary t) :
    entropy t ≤ Real.log (leaves t) / Real.log 2 ∧
      (entropy t = Real.log (leaves t) / Real.log 2 ↔ ∀ a ∈ denoms t, a = leaves t) := by
  sorry

theorem uniform_of_same : ∀ t, same t → ∀ a ∈ denoms t, a = leaves t := by
  sorry

theorem same_of_uniform (b : Bool) : ∀ t, valid b t →
      (∀ a ∈ denoms t, a = leaves t) → same t := by
  sorry

theorem maximum_iff_same {t : Tree} (ht : valid false t) :
    IsMax false (leaves t) t ↔ same t := by
  sorry

theorem count_one (binary : Bool) : count binary 1 = 1 := by
  sorry

theorem height_one (H : ℕ) : countLE 1 H = 1 := by
  sorry

theorem height_zero (n : ℕ) (hn : 1 < n) : countLE n 0 = 0 := by
  sorry

theorem level_tree_spec (ds : List ℕ) (h : ∀ d ∈ ds, 2 ≤ d) :
    valid false (levelTree ds) ∧ same (levelTree ds) ∧
      leaves (levelTree ds) = ds.prod ∧ height (levelTree ds) = ds.length := by
  sorry

theorem height_support (n H : ℕ) (hn : 1 < n) :
    (∃ t, IsMax false n t ∧ height t = H) ↔ 1 ≤ H ∧ H ≤ n.primeFactorsList.length := by
  sorry

theorem unique_iff (n : ℕ) (hn : 0 < n) : count false n = 1 ↔ n = 1 ∨ n.Prime := by
  sorry

end B2MaxChallenge
