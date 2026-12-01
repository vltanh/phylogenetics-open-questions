module

public import ReversibleTriples.Integrals
public import ReversibleTriples.Spectral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ReversibleTriples

open scoped BigOperators

/-- Theorem 3.1: exact evaluation of the three-taxon MSC spectral moment.
The three root resolvents and the one total-rate denominator are positive;
the finite-interval spectral denominator may vanish or be negative. -/
theorem historyMoment_closed (c a b h r t A B C x y z : ℝ)
    (hx : 0 < b + 2 * t * x) (hy : 0 < b + 2 * t * y)
    (hz : 0 < b + 2 * t * z) (hL : 0 < 3 * b + t * (x + y + z)) :
    historyMoment c a b h r t A B C x y z =
      closedMoment c a b h r t A B C x y z := by
  unfold historyMoment closedMoment
  rw [earlyHistory_closed a h r x y hz,
    lateHistory_closed hx hL, lateHistory_closed hy hL, lateHistory_closed hz hL]
  ring

/-- Physical nonnegative spectral parameters imply the four integrability
conditions; no triangle inequality among the eigenvalues is needed. -/
theorem historyMoment_closed_nonneg (c a h r A B C : ℝ) {b t x y z : ℝ}
    (hb : 0 < b) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    historyMoment c a b h r t A B C x y z =
      closedMoment c a b h r t A B C x y z := by
  apply historyMoment_closed
  all_goals positivity

/-- Corollary 3.3: under one common clock the triple formula uses only the
cherry age `s`, the internode duration `h`, and the two coalescence rates. -/
theorem clock_formula (c a b s h x y z : ℝ) :
    closedMoment c a b h 1 1 s s (s + h) x y z =
      c * Real.exp (-(x + y + z) * s) *
        (a * rootResponse b 1 z * Real.exp (-2 * z * h) *
            laplaceWindow (a + x + y - z) h +
          Real.exp (-(a + x + y + z) * h) *
            (b / (3 * b + x + y + z)) *
            (rootResponse b 1 x + rootResponse b 1 y + rootResponse b 1 z)) := by
  unfold closedMoment
  have he : Real.exp (-(s * x + s * y + (s + h) * z)) =
      Real.exp (-(x + y + z) * s) * Real.exp (-z * h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  have h1 : Real.exp (-z * h) * Real.exp (-z * h) = Real.exp (-2 * z * h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-z * h) * Real.exp (-(a + (x + y)) * h) =
      Real.exp (-(a + x + y + z) * h) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have harg : a + (x + y - z) = a + x + y - z := by ring
  have hden : 3 * b + (x + y + z) = 3 * b + x + y + z := by ring
  simp only [one_mul, neg_one_mul, harg, hden]
  calc
    _ = c * Real.exp (-(x + y + z) * s) *
        (a * rootResponse b 1 z * (Real.exp (-z * h) * Real.exp (-z * h)) *
            laplaceWindow (a + x + y - z) h +
          (Real.exp (-z * h) * Real.exp (-(a + (x + y)) * h)) *
            (b / (3 * b + x + y + z)) *
            (rootResponse b 1 x + rootResponse b 1 y + rootResponse b 1 z)) := by ring
    _ = _ := by rw [h1, h2]

/-- Corollary 3.4: the zero-mode probability mass is one. -/
theorem zero_mode (a b h r t A B C : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    closedMoment 1 a b h r t A B C 0 0 0 = 1 := by
  unfold closedMoment rootResponse laplaceWindow
  simp only [mul_zero, zero_mul, add_zero, sub_zero, neg_zero, Real.exp_zero, mul_one, one_mul,
    if_neg ha]
  field_simp [ha, hb]
  ring

/-- Corollary 3.5: swapping the two cherry leaves and their deterministic
exposures leaves the formula invariant. -/
theorem cherry_symmetry (c a b h r t A B C x y z : ℝ) :
    closedMoment c a b h r t A B C x y z =
      closedMoment c a b h r t B A C y x z := by
  unfold closedMoment
  have hterminal : A * x + B * y + C * z = B * y + A * x + C * z := by ring
  have hxy : x + y = y + x := by ring
  simp only [hterminal, hxy]
  ring

/-- Corollary 3.6: finite mixtures can be evaluated component by component. -/
theorem finite_mixture_closed {I : Type*} [Fintype I]
    (w c a b h r t A B C x y z : I → ℝ)
    (hx : ∀ i, 0 < b i + 2 * t i * x i)
    (hy : ∀ i, 0 < b i + 2 * t i * y i)
    (hz : ∀ i, 0 < b i + 2 * t i * z i)
    (hL : ∀ i, 0 < 3 * b i + t i * (x i + y i + z i)) :
    (∑ i, w i * historyMoment (c i) (a i) (b i) (h i) (r i) (t i)
      (A i) (B i) (C i) (x i) (y i) (z i)) =
    ∑ i, w i * closedMoment (c i) (a i) (b i) (h i) (r i) (t i)
      (A i) (B i) (C i) (x i) (y i) (z i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [historyMoment_closed (c i) (a i) (b i) (h i) (r i) (t i)
    (A i) (B i) (C i) (x i) (y i) (z i) (hx i) (hy i) (hz i) (hL i)]

end ReversibleTriples

end
