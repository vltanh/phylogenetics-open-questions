module

public import LocusQuartets.Tail

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets

/-- Nested integration over the time simplex, with the factor `k!` from
sorting the independent draws. The outer integration is over the last time. -/
def orderedMass (r H x : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, y => ∫ t in x..y, (k+1 : ℝ) * orderedMass r H x k t * proposalTimeDensity r H t

theorem orderedMass_eq (r H x : ℝ) (k : ℕ) (y : ℝ) :
    orderedMass r H x k y =
      ((Real.exp (r*y) - Real.exp (r*x)) / (Real.exp (r*H) - 1)) ^ k := by
  induction k generalizing y with
  | zero => simp [orderedMass]
  | succ k ih =>
    let F (s : ℝ) := (Real.exp (r*s) - Real.exp (r*x)) / (Real.exp (r*H) - 1)
    have hd (s : ℝ) : HasDerivAt F (proposalTimeDensity r H s) s := by
      have h := ((((hasDerivAt_id' s).const_mul r).exp).sub_const
        (Real.exp (r*x))).div_const (Real.exp (r*H) - 1)
      rw [mul_one, mul_comm (Real.exp (r*s)) r] at h
      exact h
    have hc : Continuous (fun s => (k+1 : ℝ) * F s ^ k * proposalTimeDensity r H s) := by
      unfold F proposalTimeDensity
      fun_prop
    rw [orderedMass]
    simp_rw [ih]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ^ (k+1))
      (fun s _ => show HasDerivAt (F ^ (k+1))
        ((k+1 : ℝ) * F s ^ k * proposalTimeDensity r H s) s by
          simpa only [Nat.cast_succ, Nat.add_sub_cancel] using (hd s).pow (k+1))
      (hc.intervalIntegrable x y)
    simpa only [Pi.pow_apply, F, sub_self, zero_div, zero_pow (Nat.succ_ne_zero k),
      sub_zero] using h

theorem orderedMass_full {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (k : ℕ) :
    orderedMass r H 0 k H = 1 := by
  have hd := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hH))).ne'
  rw [orderedMass_eq, mul_zero, Real.exp_zero, div_self hd, one_pow]

/-- Joint probability of exactly `k` proposals, all in the window `[x,y]`
inside `[0,H]`. The integral identity holds for arbitrary endpoints. -/
theorem proposal_window {r H : ℝ} (hr : 0 < r) (hH : 0 < H) (k : ℕ) (x y : ℝ) :
    proposals (r*H) k * orderedMass r H x k y =
      Real.exp (-((k+1 : ℝ)*(r*H))) * (Real.exp (r*y) - Real.exp (r*x))^k := by
  have hd := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hH))).ne'
  have he : 1 - Real.exp (-(r*H)) = Real.exp (-(r*H)) * (Real.exp (r*H) - 1) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [proposals, orderedMass_eq, he, mul_assoc, ← mul_pow, mul_assoc, mul_div_cancel₀ _ hd,
    mul_pow, ← mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add,
    show -(r*H) + k * -(r*H) = -((k+1 : ℝ)*(r*H)) by ring]

end LocusQuartets
