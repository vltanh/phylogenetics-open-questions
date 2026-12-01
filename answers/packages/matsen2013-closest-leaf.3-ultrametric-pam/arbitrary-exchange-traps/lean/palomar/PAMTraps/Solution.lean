import PAMTraps.Main

namespace PAMTrapsChallenge

open PAMTraps

theorem card_leaves {k : ℕ} (s : Selection k) : (leaves s).card = size s := by
  exact PAMTraps.card_leaves s

theorem dist_nonneg {k : ℕ} (x y : Leaf k) : 0 ≤ dist k x y := by
  exact PAMTraps.dist_nonneg x y

theorem dist_eq_zero_iff {k : ℕ} (x y : Leaf k) : dist k x y = 0 ↔ x = y := by
  exact PAMTraps.dist_eq_zero_iff x y

theorem dist_symm {k : ℕ} (x y : Leaf k) : dist k x y = dist k y x := by
  exact PAMTraps.dist_symm x y

theorem dist_triangle {k : ℕ} (x y z : Leaf k) :
    dist k x z ≤ dist k x y + dist k y z := by
  exact PAMTraps.dist_triangle x y z

theorem nearest_isLeast {k : ℕ} (s : Selection k) (hk : 1 ≤ k)
    (hf : Feasible s) (x : Leaf k) :
    IsLeast {r : ℝ | ∃ y, Selected s y ∧ dist k x y = r} (nearest s x) := by
  exact PAMTraps.nearest_isLeast s hk hf x

theorem exchanges_bad {k : ℕ} (s : Selection k) : exchanges (bad k) s = s.mediums.card := by
  exact PAMTraps.exchanges_bad s

theorem cost_profile {k : ℕ} (s : Selection k) (hk : 1 ≤ k) (hf : Feasible s) :
    cost s = if s.anchor then baseline k + 2 * s.mediums.card
      else baseline k + ((k : ℝ) - s.mediums.card) * slope k - gap k := by
  exact PAMTraps.cost_profile s hk hf

theorem bad_cost (k : ℕ) (hk : 1 ≤ k) : cost (bad k) = baseline k := by
  exact PAMTraps.bad_cost k hk

theorem good_cost (k : ℕ) (hk : 1 ≤ k) : cost (good k) = baseline k - gap k := by
  exact PAMTraps.good_cost k hk

theorem all_proper_exchanges_worse {k : ℕ} (s : Selection k) (hk : 2 ≤ k)
    (hf : Feasible s) (hpos : 0 < exchanges (bad k) s)
    (hlt : exchanges (bad k) s < k) : cost (bad k) + 2 ≤ cost s := by
  exact PAMTraps.all_proper_exchanges_worse s hk hf hpos hlt

theorem good_unique {k : ℕ} (s : Selection k) (hk : 2 ≤ k) (hf : Feasible s)
    (hne : s ≠ good k) : cost (good k) < cost s := by
  exact PAMTraps.good_unique s hk hf hne

theorem escape_iff_good {k : ℕ} (s : Selection k) (hk : 2 ≤ k) (hf : Feasible s) :
    cost s < cost (bad k) ↔ s = good k := by
  exact PAMTraps.escape_iff_good s hk hf

theorem improving_exchange_radius {k : ℕ} (s : Selection k) (hk : 2 ≤ k)
    (hf : Feasible s) (hi : cost s < cost (bad k)) : exchanges (bad k) s = k := by
  exact PAMTraps.improving_exchange_radius s hk hf hi

theorem perturbed_gap {α : Type*} (f g : α → ℝ) (x y : α) (δ : ℝ)
    (hxy : f x + 2 ≤ f y) (hδ : δ < 1)
    (hx : |g x - f x| ≤ δ) (hy : |g y - f y| ≤ δ) : g x < g y := by
  exact PAMTraps.perturbed_gap f g x y δ hxy hδ hx hy

end PAMTrapsChallenge
