module
public import WidthIncrease.Defs
public noncomputable section
namespace WidthIncrease
open Filter Topology
open scoped BigOperators

theorem signed_gain (t : Tree) (ht : 2 ≤ t.size) :
    (∃ j < t.height, (t.gain : ℤ) = (t.level (j+1) : ℤ) - t.level j) ∧
    (∀ j < t.height, (t.level (j+1) : ℤ) - t.level j ≤ t.gain) := by
  sorry

theorem support (t : Tree) (ht : 2 ≤ t.size) :
    1 ≤ t.gain ∧ t.gain ≤ t.size/2 ∧ (t.gain = 1 ∨ 2 ∣ t.gain) := by
  sorry

theorem uniform_transfer (n c : ℕ) (hn : 2 ≤ n) :
    slots c n 1 (n-1) = capCount .uniform n c := by
  sorry

theorem frontier_transfer (M : Model) (n c : ℕ) (hn : 2 ≤ n) :
    (if c = 0 then 0 else frontier M c (3*n+2) true [n] [] 0) = capCount M n c := by
  sorry

theorem model_counts (n : ℕ) (hn : 2 ≤ n) :
    total .yule n = (n-1).factorial ∧ total .uniform n * n = (2*n-2).choose (n-1) := by
  sorry

theorem moments (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    mean M n = raw M n 1 ∧ variance M n = raw M n 2 - (raw M n 1)^2 := by
  sorry

theorem tree_bounds (t : Tree) (ht : 2 ≤ t.size) :
    t.width - 1 ≤ t.height * t.gain ∧
    (t.gain : ℝ) ≤ blockScale (bfsWord t) * Real.sqrt t.width := by
  sorry

theorem uniform_growth (p : ℝ) (hp : 0 < p) :
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop, average .uniform n (fun t => (t.gain : ℝ)^p)
      ≤ K * (n : ℝ)^(p/4) * (Real.log n)^(p/2) := by
  sorry

theorem yule_growth :
    ∃ a > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      average .yule n (fun t => if (t.gain : ℝ) < a*n/(Real.log n)^(3/2 : ℝ) then 1 else 0)
      ≤ K / (Real.log n)^2 := by
  sorry

theorem separation (b : ℝ) (hb : 0 < b) :
    ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      pdaError n ≤ K/(n : ℝ)^b ∧ yuleError n ≤ K/(Real.log n)^2 := by
  sorry

theorem four_leaves :
    mean .uniform 4 = 6/5 ∧ variance .uniform 4 = 4/25 ∧
    mean .yule 4 = 4/3 ∧ variance .yule 4 = 2/9 := by
  sorry

end WidthIncrease
