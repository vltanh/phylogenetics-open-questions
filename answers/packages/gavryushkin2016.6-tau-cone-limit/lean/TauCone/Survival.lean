import TauCone.Defs

set_option autoImplicit false

namespace TauCone

theorem survival_formula (k t : ℕ) (hk : 2 ≤ k) :
    survival k t = ((k:ℝ)-1)*((k:ℝ)+(t:ℝ)+1) /
      (((k:ℝ)+1)*((k:ℝ)+(t:ℝ)-1)) := by
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  induction t with
  | zero =>
    simp only [survival, Nat.cast_zero, add_zero]
    have h1 : (k:ℝ)-1 ≠ 0 := by linarith
    have h2 : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
  | succ t ih =>
    have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : (k:ℝ)-1 ≠ 0 := by linarith
    have h2 : (k:ℝ)+1 ≠ 0 := by positivity
    have h3 : (k:ℝ)+(t:ℝ)-1 ≠ 0 := by linarith
    have h4 : (k:ℝ)+(t:ℝ) ≠ 0 := by linarith
    have h5 : (k:ℝ)+(t:ℝ)+1 ≠ 0 := by positivity
    simp only [survival, ih, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
    field_simp [h1,h2,h3,h4,h5]
    <;> ring

theorem cherry_tail_formula (k t : ℕ) (hk : 2 ≤ k) :
    1-survival k t = cherryBound (k+t) k := by
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : (k:ℝ)+1 ≠ 0 := by positivity
  have h2 : (k:ℝ)+(t:ℝ)-1 ≠ 0 := by linarith
  rw [survival_formula k t hk]
  unfold cherryBound
  push_cast
  field_simp
  <;> ring

/-- The product formula is forced by the actual constant conditional merge
hazard; no desired survival formula is assumed. -/
theorem survival_unique (k : ℕ) (s : ℕ → ℝ) (h0 : s 0 = 1)
    (hstep : ∀ t, s (t+1) = s t *
      (1-2/(((k:ℝ)+(t:ℝ)+1)*((k:ℝ)+(t:ℝ))))) :
    ∀ t, s t = survival k t := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [hstep, ih]; rfl

end TauCone
