module

public import LocusQuartets.GrowthEvent

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Coupling

open Rates

variable (p : Rates) {t s : ℝ}

/-- Conditional chance that a single proposal lies on the root interval. -/
def above (t s : ℝ) := orderedMass p.rate (span t s) 0 1 s

/-- Conditional chance that both proposals lie in the middle interval. -/
def inside (t s : ℝ) := orderedMass p.rate (span t s) s 2 (s+t)

private theorem probability_bounds (H x y : ℝ) (k : ℕ)
    (hH : 0 < H) (hx : 0 ≤ x) (hy : x ≤ y) (hz : y ≤ H) :
    orderedMass p.rate H x k y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [orderedMass_eq]
  have h : 0 < Real.exp (p.rate * H) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos p.rate_pos hH))
  have h₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy p.rate_pos.le)
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz p.rate_pos.le)
  have h₃ := Real.one_le_exp_iff.mpr (mul_nonneg p.rate_pos.le hx)
  have hd := div_nonneg (sub_nonneg.mpr h₁) h.le
  exact ⟨pow_nonneg hd _,pow_le_one₀ hd ((div_le_one h).mpr (sub_le_sub h₂ h₃))⟩

theorem above_bounds (ht : 0 < t) (hs : 0 ≤ s) : above p t s ∈ Set.Icc (0 : ℝ) 1 :=
  probability_bounds _ _ _ _ _ (by unfold span; positivity) le_rfl hs
    (by unfold span; linarith [show 0 ≤ t^3 by positivity])

theorem inside_bounds (ht : 0 < t) (hs : 0 ≤ s) : inside p t s ∈ Set.Icc (0 : ℝ) 1 :=
  probability_bounds _ _ _ _ _ (by unfold span; positivity) hs
    (le_add_of_nonneg_right ht.le) (le_add_of_nonneg_right (by positivity))

theorem above_zero (t : ℝ) : above p t 0 = 0 := by simp [above,orderedMass_eq]

theorem after_above (ht : 0 < t) (hs : 0 ≤ s) :
    1 - above p t s = orderedMass p.rate (span t s) s 1 (span t s) := by
  have h : 0 < span t s := by unfold span; positivity
  have h₁ := ((sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos p.rate_pos h)))).ne'
  simp only [above,orderedMass_eq,mul_zero,Real.exp_zero,pow_one]
  field_simp
  ring

/-- Translate the whole window and add an interval before it. -/
theorem shift_window (u : Extension) (x y : ℝ) (k : ℕ) :
    p.mass u.t (u.a+u.d) k * orderedMass p.rate (span u.t (u.a+u.d)) (x+u.d) k (y+u.d) =
      p.carried u k * orderedMass p.rate (span u.t u.a) x k y := by
  have h : span u.t (u.a+u.d) = span u.t u.a + u.d := by unfold span; ring
  rw [mass,carried,mass,mul_assoc (Real.exp _),proposal_window p.rate_pos u.total_pos,
    proposal_window p.rate_pos u.span_pos,h,mul_add p.rate y,mul_add p.rate x,Real.exp_add,
    Real.exp_add (p.rate*x),← sub_mul,mul_pow,← Real.exp_natCast_mul]
  rw [mul_comm ((Real.exp (p.rate*y) - Real.exp (p.rate*x))^k),← mul_assoc,← Real.exp_add,
    ← mul_assoc (Real.exp (-p.rate*u.d)),← Real.exp_add]
  congr 2
  ring

theorem shift_above (u : Extension) :
    p.mass u.t (u.a+u.d) 1 * (1-above p u.t (u.a+u.d)) =
      p.carried u 1 * (1-above p u.t u.a) := by
  rw [after_above p u.time u.after.le,after_above p u.time u.start]
  have h := shift_window p u u.a (span u.t u.a) 1
  rw [show span u.t u.a + u.d = span u.t (u.a+u.d) by unfold span; ring] at h
  exact h

theorem shift_inside (u : Extension) :
    p.mass u.t (u.a+u.d) 2 * inside p u.t (u.a+u.d) =
      p.carried u 2 * inside p u.t u.a := by
  have h := shift_window p u u.a (u.a+u.t) 2
  rw [add_right_comm u.a u.t u.d] at h
  exact h

theorem reference_height (hp : p.u = 0) (t : ℝ) : p.height t = span t (2*t^3) := by
  simp [height,upper,first,hp,span]

theorem reference_above (hp : p.u = 0) (ht : 0 < t) :
    p.mass t (2*t^3) 1 * above p t (2*t^3) = p.single t (p.window 0 (2*t^3)) := by
  simpa only [load,reference_height p hp,mass,above,Focal.windowMass,zero_add] using
    Focal.single_mass t ht p 0 (2*t^3)

theorem reference_inside (hp : p.u = 0) (ht : 0 < t) :
    p.mass t (2*t^3) 2 * inside p t (2*t^3) = p.both t := by
  have hu : p.upper t = 2*t^3 := by simp [upper,first,hp]
  simpa only [load,reference_height p hp,mass,inside,Focal.windowMass,hu] using
    Focal.double_mass t ht p

end LocusQuartets.Coupling
