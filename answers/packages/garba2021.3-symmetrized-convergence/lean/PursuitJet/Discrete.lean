import PursuitJet.Defs

namespace PursuitJet

/-- A finite Gronwall certificate. The local error inequality is a hypothesis;
the accumulated error bound is proved, not assumed. -/
theorem finite_error_bound {e : ℕ → ℝ} {q δ : ℝ} {m : ℕ}
    (hq : 1 ≤ q) (hδ : 0 ≤ δ) (h0 : e 0 = 0)
    (hstep : ∀ j < m, e (j + 1) ≤ q * e j + δ) :
    e m ≤ (m : ℝ) * δ * q ^ m := by
  have all : ∀ j ≤ m, e j ≤ (j : ℝ) * δ * q ^ j := by
    intro j
    induction j with
    | zero => intro _; simp [h0]
    | succ j ih =>
      intro hj
      have hjm : j < m := Nat.lt_of_succ_le hj
      have hprev := ih (Nat.le_of_lt hjm)
      have hp : 1 ≤ q ^ (j + 1) := one_le_pow₀ hq
      calc
        e (j + 1) ≤ q * e j + δ := hstep j hjm
        _ ≤ q * ((j : ℝ) * δ * q ^ j) + δ := by
          exact add_le_add_left (mul_le_mul_of_nonneg_left hprev (by linarith : 0 ≤ q)) δ
        _ ≤ q * ((j : ℝ) * δ * q ^ j) + δ * q ^ (j + 1) := by
          have hδp : δ ≤ δ * q ^ (j + 1) := by
            nlinarith [mul_le_mul_of_nonneg_left hp hδ]
          linarith
        _ = ((j + 1 : ℕ) : ℝ) * δ * q ^ (j + 1) := by
          simp only [Nat.cast_add, Nat.cast_one, pow_succ]
          ring
  exact all m le_rfl

/-- The standard exponential form makes the fixed-time convergence rate explicit. -/
theorem mesh_error_bound {e : ℕ → ℝ} {L D h T : ℝ} {m : ℕ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (hm : (m : ℝ) * h ≤ T) (h0 : e 0 = 0)
    (hstep : ∀ j < m, e (j + 1) ≤ (1 + L * h) * e j + D * h ^ 2) :
    e m ≤ D * h * T * Real.exp (L * T) := by
  have hq : 1 ≤ 1 + L * h := by nlinarith [mul_nonneg hL hh]
  have hb := finite_error_bound hq (show 0 ≤ D * h ^ 2 by positivity) h0 hstep
  have hpow : (1 + L * h) ^ m ≤ Real.exp (L * h * (m : ℝ)) := by
    rw [Real.exp_mul_natCast]
    apply pow_le_pow_left₀ (by positivity)
    simpa [add_comm] using Real.add_one_le_exp (L * h)
  have hexp : Real.exp (L * h * (m : ℝ)) ≤ Real.exp (L * T) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    e m ≤ (m : ℝ) * (D * h ^ 2) * (1 + L * h) ^ m := hb
    _ ≤ (m : ℝ) * (D * h ^ 2) * Real.exp (L * h * (m : ℝ)) := by gcongr
    _ = D * h * ((m : ℝ) * h) * Real.exp (L * h * (m : ℝ)) := by ring
    _ ≤ D * h * T * Real.exp (L * T) := by gcongr

/-- Local approximation, stability, and reference-defect estimates imply the
error recurrence. This does not assume a discrete-to-continuous limit. -/
theorem one_step_error {X : Type*} [MetricSpace X]
    (Φ : X → X) (x y xnext ynext : X) {q δ₁ δ₂ : ℝ}
    (happrox : dist xnext (Φ x) ≤ δ₁)
    (hstable : dist (Φ x) (Φ y) ≤ q * dist x y)
    (href : dist (Φ y) ynext ≤ δ₂) :
    dist xnext ynext ≤ q * dist x y + (δ₁ + δ₂) := by
  have h1 := dist_triangle xnext (Φ x) ynext
  have h2 := dist_triangle (Φ x) (Φ y) ynext
  linarith

end PursuitJet
