module

public import CriticalCensus.Rates

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem rate_lower {d : ℕ} {L : Frame d} {a c A : ℝ} {Q : Fin (d+1) → Block d}
    (ha : 0 < a) (hQ : controlled L a Q c A) {π : Vec (d+1)}
    (hπ : ∀ i, 0 < π i) (hπ' : ∑ i, π i = 1) (t : Vec d) :
    c * ‖t‖^2 ≤ mixedRate L a Q π t := by
  let D := 2 * ‖t‖ + 1
  let r := a * D⁻¹
  have hD : 0 < D := by unfold D; positivity
  have hr : 0 < r := mul_pos ha (inv_pos.mpr hD)
  have hscaled : inDomain a (r • t) := by
    intro i
    have h : |(a⁻¹ • r • t) i| < 1/2 := by
      rw [smul_smul, show a⁻¹ * r = D⁻¹ from inv_mul_cancel_left₀ ha.ne' _,
        Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hD), inv_mul_lt_iff₀ hD]
      have hi : |t i| ≤ ‖t‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm t i
      unfold D
      linarith only [hi]
    exact ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2⟩
  have hrate (i) : c * ‖t‖^2 ≤ rateForm L a (Q i) t := by
    have h := (hQ i _ hscaled).2.1
    rw [rate_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_left_comm c] at h
    exact le_of_mul_le_mul_left h (sq_pos_of_pos hr)
  calc
    _ = ∑ i, π i * (c * ‖t‖^2) := by rw [← Finset.sum_mul, hπ', one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrate i) (hπ i).le

private theorem avg_centered_sq {α : Type} (P : FinLaw α) (g : α → ℝ) :
    P.avg (fun y => (g y - P.avg g)^2 / 2) =
      (P.avg (fun y => (g y)^2) - (P.avg g)^2) / 2 := by
  have heq (y) : (g y - P.avg g)^2 = (g y)^2 - (2 * P.avg g) * g y + (P.avg g)^2 := by ring
  simp only [div_eq_inv_mul, heq, P.avg_mul, P.avg_add, P.avg_sub, P.avg_const]
  ring

theorem rate_identity {d b H h : ℕ} {F : Family d} {π : Vec (d+1)}
    {A V : ℕ → Channel d} {Q : Fin (d+1) → Block d} (hh : H ≤ h) (hh' : h ≤ 2*H)
    (hm : momentsMatch F b H π A V) (hQ : ∀ i, describes (Q i) F h [i])
    (L : Frame d) (t : Vec d) :
    mixedRate L (scale b h) Q π t =
      form (V h) ((2 * Real.pi) • (LinearMap.toMatrix' L.toLinearMap).transpose.mulVec t) / 2 := by
  let u := (2 * Real.pi) • (LinearMap.toMatrix' L.toLinearMap).transpose.mulVec t
  let g (y : Level (d+1)) := dotProduct u (centered b π h y)
  have hproj (v : Vec d) : dotProduct u v = 2 * Real.pi * dotProduct t (L v) := by
    unfold u
    rw [smul_dotProduct, smul_eq_mul, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
      LinearMap.toMatrix'_mulVec]
    rfl
  have hshift (y : Level (d+1)) :
      centered b π h y = divided (scale b h) y - (scale b h)⁻¹ • offset b π h := by
    funext i
    simp only [centered, divided, scale, offset, Pi.smul_apply, smul_eq_mul, realPoint, projected,
      Int.cast_natCast, Pi.sub_apply, div_eq_inv_mul, mul_sub]
  have hangle (P : Block d) (y : Level (d+1)) :
      2 * Real.pi * angle L (scale b h) P t y = g y - P.avg g := by
    let C := dotProduct u (blockCenter (scale b h) P) -
      dotProduct u ((scale b h)⁻¹ • offset b π h)
    have hid (z) : 2 * Real.pi * angle L (scale b h) P t z = g z - C := by
      rw [angle, ← hproj, fluctuation, dotProduct_sub]
      unfold g C
      rw [hshift, dotProduct_sub, sub_sub_sub_cancel_right]
    have hmean := congrArg P.avg (funext hid)
    rw [P.avg_mul, angle_mean, mul_zero, P.avg_sub, P.avg_const] at hmean
    rw [hid, sub_eq_zero.mp hmean.symm]
  rw [mixedRate, ← (hm h hh hh').2.2 u, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_assoc]
  congr 1
  simp only [rateForm, hangle, avg_centered_sq, variance]
  rw [hQ i, hQ i]

end CriticalCensus
