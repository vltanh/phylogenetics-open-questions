module

public import CriticalCensus.Defs

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem unit_mass_error {d : ℕ} {p q : Vec d → ℝ} (ip : Integrable p)
    (iq : Integrable q) (hq : ∀ z, 0 ≤ q z) (mp : (∫ z, p z) = 1) (mq : (∫ z, q z) = 1)
    {x : Vec d} {K : ℝ} (iw : Integrable (weighted p (fun z => K * q z) x))
    (iq₂ : Integrable (fun z => (1 + ‖z-x‖^2) * q z)) :
    Integrable (weighted p q x) ∧
    (∫ z, weighted p q x z) ≤
      (1 + ∫ z, (1 + ‖z-x‖^2) * q z) * ∫ z, weighted p (fun z => K * q z) x z := by
  let f := weighted p (fun z => K * q z) x
  let g := fun z => (1 + ‖z-x‖^2) * q z
  let B := ∫ z, f z
  have hmass : |1 - K| ≤ B := by
    have h := abs_integral_le_integral_abs (μ := volume) (f := fun z => p z - K * q z)
    rw [integral_sub ip (iq.const_mul K), integral_const_mul, mp, mq, mul_one] at h
    refine h.trans (integral_mono (ip.sub (iq.const_mul K)).abs iw ?_)
    intro z
    exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have hdom (z : Vec d) : weighted p q x z ≤ f z + B * g z := by
    unfold f g weighted
    rw [mul_left_comm B, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_sub_le (p z) (K * q z) (q z)).trans (add_le_add le_rfl ?_)
    rw [abs_sub_comm, ← one_sub_mul, abs_mul, abs_of_nonneg (hq z)]
    exact mul_le_mul_of_nonneg_right hmass (hq z)
  have hi : Integrable (fun z => f z + B * g z) := iw.add (iq₂.const_mul B)
  have hc : Continuous (fun z => 1 + ‖z-x‖^2) := by fun_prop
  have hm : AEStronglyMeasurable (weighted p q x) volume :=
    hc.aestronglyMeasurable.mul (ip.sub iq).abs.aestronglyMeasurable
  have hnonneg (z) : 0 ≤ weighted p q x z := by unfold weighted; positivity
  have hw := hi.mono_nonneg hm (.of_forall hnonneg) (.of_forall hdom)
  refine ⟨hw, (integral_mono hw hi hdom).trans_eq ?_⟩
  rw [integral_add iw (iq₂.const_mul B), integral_const_mul, add_mul, one_mul, mul_comm B]

end CriticalCensus
