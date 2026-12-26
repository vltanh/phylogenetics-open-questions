import ExactCycleTest.Defs

open scoped BigOperators
open ExactCycleTest
namespace ExactCycleTestChallenge

theorem three_cycle_image (i : Axis) (p : CF) :
    (∃ t : TriangleParameters, threeCycle i t = p) ↔
      ∃ x : ℝ, 1 / 6 < x ∧ x < 1 ∧ branch i x = p := by sorry

theorem four_cycle_inverse (p : CF) (hp : simplex p)
    (hpos : 0 < p 2) (h02 : p 2 < p 0) (h12 : p 2 < p 1) :
    let gamma := (1 + p 1 - p 0) / 2
    let u := 3 * p 2 / (1 + p 0 - p 1)
    let v := 3 * p 2 / (1 + p 1 - p 0)
    0 < gamma ∧ gamma < 1 ∧ 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧ fourCycle gamma u v = p := by sorry

theorem tail_polynomial (a s x : ℝ) (n : ℕ) (i : Axis) (hn : 0 < n)
    (ha : 0 ≤ a) (hlt : a < 1) (hx : a ≤ x) (hx1 : x ≤ 1) :
    trinomialTail a n (branch i x) s = bernstein n (tailControls a n s) x := by sorry

theorem finite_composite_size {X : Type*} [Fintype X]
    (p : Law X) (score u : X → ℝ) (alpha : ℝ) (ha : 0 ≤ alpha)
    (hu : ∀ x, tail p score (score x) ≤ u x) :
    weightedReject alpha u p ≤ alpha := by sorry

theorem sublevel_no_gap (f : ℕ → ℝ) (n u v w : ℕ) (s : ℝ)
    (hconvex : ∀ i j, i ≤ j → j < n → f (i + 1) - f i ≤ f (j + 1) - f j)
    (hu : u ≤ v) (hv : v ≤ w) (hw : w ≤ n)
    (hleft : f u < s) (hright : f w < s) : f v < s := by sorry

theorem restrict_polynomial (n : ℕ) (b : ℕ → ℝ) (l r t : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    bernstein n (restrict n b l r) t = bernstein n b (l + (r - l) * t) := by sorry

theorem restrict_adjacent (n k : ℕ) (b : ℕ → ℝ) (l r : ℝ)
    (hk : k < n) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hb : ∀ i, i ≤ n → 0 ≤ b i ∧ b i ≤ 1) :
    |restrict n b l r (k + 1) - restrict n b l r k| ≤ r - l := by sorry

theorem branch_clamp_minimum (a x : ℝ) (p : CF) (i : Axis)
    (hp : simplex p) (ha : 0 ≤ a) (hax : a ≤ x) (hx : x ≤ 1) :
    distanceToBranch a i p ≤ lossL1 p (branch i x) := by sorry

theorem branch_clamp_formula (a : ℝ) (p : CF) (i j k : Axis)
    (hp : simplex p) (ha : 0 ≤ a ∧ a ≤ 1)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let delta := max 0 (a - p i)
    distanceToBranch a i p = delta + max delta |p j - p k| := by sorry

end ExactCycleTestChallenge
