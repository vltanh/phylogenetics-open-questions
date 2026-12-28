import BoundedDup.Composition

namespace BoundedDup

theorem threshold_equivalence {α : Type*} (b : Tree (Tree α)) (h : OverlapPlan b)
    (D : Set (α → Path)) (k : ℕ) :
    (∃ loc ∈ D, cost loc (flatten b) ≤ k + innerCount b) ↔
      ∃ loc ∈ D, forestCost loc b ≤ k := by
  constructor
  · rintro ⟨loc, hd, hc⟩
    rw [composition_cost b h loc] at hc
    exact ⟨loc, hd, by omega⟩
  · rintro ⟨loc, hd, hc⟩
    refine ⟨loc, hd, ?_⟩
    rw [composition_cost b h loc]
    omega

theorem minimizers_equivalence {α : Type*} (b : Tree (Tree α)) (h : OverlapPlan b)
    (D : Set (α → Path)) (loc : α → Path) :
    Minimizes D (fun s => cost s (flatten b)) loc ↔
      Minimizes D (fun s => forestCost s b) loc := by
  dsimp only [Minimizes]
  constructor
  · rintro ⟨hd, hm⟩
    refine ⟨hd, fun other ho => ?_⟩
    have hh := hm other ho
    rw [composition_cost b h loc, composition_cost b h other] at hh
    omega
  · rintro ⟨hd, hm⟩
    refine ⟨hd, fun other ho => ?_⟩
    rw [composition_cost b h loc, composition_cost b h other]
    exact Nat.add_le_add_right (hm other ho) _

theorem minimum_value_equivalence {α : Type*} (b : Tree (Tree α))
    (h : OverlapPlan b) (D : Set (α → Path)) (k : ℕ) :
    MinimumValue D (fun s => cost s (flatten b)) (k + innerCount b) ↔
      MinimumValue D (fun s => forestCost s b) k := by
  dsimp only [MinimumValue]
  constructor
  · rintro ⟨⟨loc, hd, hv⟩, hm⟩
    constructor
    · refine ⟨loc, hd, ?_⟩
      rw [composition_cost b h loc] at hv
      omega
    · intro loc hd
      have hh := hm loc hd
      rw [composition_cost b h loc] at hh
      omega
  · rintro ⟨⟨loc, hd, hv⟩, hm⟩
    constructor
    · exact ⟨loc, hd, by rw [composition_cost b h loc, hv]⟩
    · intro loc hd
      rw [composition_cost b h loc]
      exact Nat.add_le_add_right (hm loc hd) _

theorem excess_cost_preserved {α : Type*} (b : Tree (Tree α)) (h : OverlapPlan b)
    (loc : α → Path) (k : ℕ) :
    cost loc (flatten b) - (k + innerCount b) = forestCost loc b - k := by
  rw [composition_cost b h loc]
  omega

/-- The first constant in the L-reduction on instances with positive optimum. -/
theorem offset_optimum_bound (k c : ℕ) (hk : 0 < k) : k + c ≤ (c + 1) * k := by
  have hc : c ≤ c * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left c (Nat.succ_le_of_lt hk)
  calc
    k + c ≤ k + c * k := Nat.add_le_add_left hc k
    _ = (c + 1) * k := by ring

theorem approximation_transfer {α : Type*} (b : Tree (Tree α)) (h : OverlapPlan b)
    (loc : α → Path) (k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 ≤ ε)
    (ha : (cost loc (flatten b) : ℝ) ≤
      (1 + ε) * ((k : ℝ) + (innerCount b : ℝ))) :
    (forestCost loc b : ℝ) ≤ (1 + (leafCount b : ℝ) * ε) * (k : ℝ) := by
  have hcost := composition_cost b h loc
  have hcount := counts_relation b
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hc' : (0 : ℝ) ≤ (innerCount b : ℝ) := by positivity
  have hcount' : (leafCount b : ℝ) = (innerCount b : ℝ) + 1 := by
    exact_mod_cast hcount
  have hcost' : (cost loc (flatten b) : ℝ) =
      (forestCost loc b : ℝ) + (innerCount b : ℝ) := by exact_mod_cast hcost
  have hmul : ε * (innerCount b : ℝ) ≤ ε * (innerCount b : ℝ) * (k : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk' (mul_nonneg hε hc')
  rw [hcost'] at ha
  rw [hcount']
  nlinarith

/-- The published five-tree source family gives a +4 threshold and ≤5 copies. -/
theorem five_tree_decision {α : Type*} [DecidableEq α] (b : Tree (Tree α))
    (a : α) (ha : CommonLabel a b) (hu : All Unique b) (hf : leafCount b = 5)
    (D : Set (α → Path)) (k : ℕ) :
    ((∃ loc ∈ D, cost loc (flatten b) ≤ k + 4) ↔
      ∃ loc ∈ D, forestCost loc b ≤ k) ∧
      (∀ x, copies x (flatten b) ≤ 5) := by
  have hi : innerCount b = 4 := by have := counts_relation b; omega
  constructor
  · simpa only [hi] using threshold_equivalence b (common_label_overlap_plan b a ha) D k
  · intro x
    simpa only [hf] using multiplicity_bound b hu x

end BoundedDup
