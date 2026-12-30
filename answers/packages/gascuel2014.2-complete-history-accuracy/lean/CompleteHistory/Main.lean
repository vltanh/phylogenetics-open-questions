import CompleteHistory.Edges
import CompleteHistory.ClosedForm
import CompleteHistory.Limits

namespace CompleteHistory
open Filter
open scoped Topology
noncomputable section

/-- A finite scale limit forces p to zero when the number of leaves diverges. -/
theorem flip_tends_zero_of_finite_scale (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto p atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq := hscale.mul hinv
  have heq : (fun n : ℕ => (((n : ℝ) + 1) * (p n) ^ 2) * (1 / ((n : ℝ) + 1))) =
      (fun n => (p n) ^ 2) := by
    funext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn] <;> ring
  rw [heq, mul_zero] at hsq
  have hsqrt := hsq.sqrt
  have hs : (fun n => Real.sqrt ((p n) ^ 2)) = p := by
    funext n
    exact Real.sqrt_sq (hp n)
  rw [hs, Real.sqrt_zero] at hsqrt
  exact hsqrt

/-- Critical-window theorem with no separate small-p premise. -/
theorem accuracy_sequence_window (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto (fun n => accuracy (p n) n) atTop (𝓝 (Real.exp (-5 * lam))) := by
  exact accuracy_critical_window p (fun n => n) lam hp
    (flip_tends_zero_of_finite_scale p lam hp hscale) hscale

theorem tree_sequence_eq (p : ℕ → ℝ) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1) :
    (fun n => bayesValue (p n) (T n)) = (fun n => accuracy (p n) n) := by
  funext n
  have hq : 1 - p n ≠ 0 := by have h := hpHalf n; linarith
  rw [bayesValue_eq_accuracy (p n) hq (T n), hn n]
  simp

/-- Arbitrary changing tree shapes, with n+1 leaves at index n. -/
theorem tree_critical_window (p : ℕ → ℝ) (lam : ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1)
    (hscale : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 lam)) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 (Real.exp (-5 * lam))) := by
  rw [tree_sequence_eq p hpHalf T hn]
  exact accuracy_sequence_window p lam hp hscale

theorem tree_consistency_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop (𝓝 0) := by
  rw [tree_sequence_eq p hpHalf T hn]
  exact accuracy_consistency_iff p hp hpHalf

theorem tree_vanishing_iff (p : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ p n) (hpHalf : ∀ n, p n ≤ 1 / 2)
    (T : ℕ → Tree) (hn : ∀ n, leaves (T n) = n + 1) :
    Tendsto (fun n => bayesValue (p n) (T n)) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p n) ^ 2) atTop atTop := by
  rw [tree_sequence_eq p hpHalf T hn]
  exact accuracy_vanishing_iff p hp hpHalf

end
end CompleteHistory
