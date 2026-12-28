module

public import FalseBridge.Defs

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace FalseBridge

open scoped BigOperators

/-- Exact evaluation of the literal parent-routing/population-edge experiment. -/
theorem coalescent_table : ∀ q : Fin 15, ∀ j : Fin 3, cf q j = cfTable q j := by decide +kernel

theorem cf_probability : ∀ q : Fin 15,
    (∑ j, cfTable q j) = 1 ∧ ∀ j, 0 < cfTable q j := by decide +kernel

theorem cut_rows : ∀ q : Fin 15, q.val < 6 →
    cfTable q 1 = cfTable q 2 ∧ 1/3 < cfTable q 0 := by decide +kernel

theorem cut_majority_gap : ∀ q : Fin 15, q.val < 6 →
    (1/64 : ℚ) < cfTable q 0-cfTable q 1 := by decide +kernel

theorem blob_minimum_gap : ∀ q : Fin 15, 6 ≤ q.val →
    ∀ j : Fin 3, j ≠ minimumIndex q →
      (1/64 : ℚ) < cfTable q j-cfTable q (minimumIndex q) := by decide +kernel

/-- No absent displayed-quartet coordinate exceeds a displayed coordinate. -/
theorem no_quartet_anomalies : ∀ q : Fin 15, ∀ i j : Fin 3,
    i ∉ expectedDisplayed q → j ∈ expectedDisplayed q →
      cfTable q i < cfTable q j := by decide +kernel

theorem population_distance : ∀ a b : Fin 6, nqDistance a b = distanceTable a b := by decide +kernel

/-- Stability of the order decision under explicit coordinate perturbations. -/
theorem minimum_stable (q : Fin 15) (hq : 6 ≤ q.val) (p : Fin 3 → ℝ)
    (hp : ∀ j, |p j-(cfTable q j : ℝ)| < 1/128) :
    ∀ j, j ≠ minimumIndex q → p (minimumIndex q) < p j := by
  intro j hj
  have hg : (1/64 : ℝ) < (cfTable q j : ℝ)-(cfTable q (minimumIndex q) : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (blob_minimum_gap q hq j hj)
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using h
  have h1 := (abs_lt.mp (hp j)).1
  have h2 := (abs_lt.mp (hp (minimumIndex q))).2
  linarith

/-- All categorical decisions persist under the stated coordinate error,
provided the six structurally tree-like rows retain their minor equality. -/
theorem decisions_stable (p : Fin 15 → Fin 3 → ℝ)
    (hp : ∀ q j, |p q j-(cfTable q j : ℝ)| < 1/128)
    (he : ∀ q : Fin 15, q.val < 6 → p q 1 = p q 2) :
    (∀ q : Fin 15, q.val < 6 → p q 1 = p q 2 ∧ p q 1 < p q 0) ∧
    (∀ q : Fin 15, 6 ≤ q.val → ∀ j, j ≠ minimumIndex q →
      p q (minimumIndex q) < p q j) := by
  constructor
  · intro q hq
    refine ⟨he q hq, ?_⟩
    have hg : (1/64 : ℝ) < (cfTable q 0 : ℝ)-(cfTable q 1 : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).mpr (cut_majority_gap q hq)
      simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] using h
    have h0 := (abs_lt.mp (hp q 0)).1
    have h1 := (abs_lt.mp (hp q 1)).2
    linarith
  · intro q hq
    exact minimum_stable q hq (p q) (hp q)

end FalseBridge
