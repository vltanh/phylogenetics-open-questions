module

public import TriangleCoordinates.Normalization

@[expose] public section
namespace TriangleCoordinates

noncomputable section

theorem gain_formulas (s : Ratios) (r : ℝ) (hr : admissible s r) :
    let o := unitObs s
    gain (liftCore s r) .A = r*delta o/P o r ∧
    gain (liftCore s r) .B = r/U o r ∧
    gain (liftCore s r) .C = 1/(1+r) := by
  obtain ⟨h,hp⟩ := normalized_unique _ (recover_positive _ _ hr.1 hr.2) s
    (observe_recover_allowed _ _ hr.1 hr.2)
  have hh (t : Port) : gain (liftCore s r) t = (leg (recover (unitObs s) r) t)⁻¹ := by
    have he : (gain (liftCore s r) t)⁻¹ = leg (recover (unitObs s) r) t := by
      have hs := congrArg (fun p => leg p t) hp
      cases t <;> exact hs
    rw [← he,inv_inv]
  intro o
  rw [hh,hh,hh]
  simp only [leg,recover,inv_div,V,unitObs,one_div]
  exact ⟨rfl,rfl,trivial⟩

theorem port_bound (r : ℝ) :
    let s : Ratios := ⟨21/20,51/50,9/10⟩
    admissible s r → gain (liftCore s r) .C ≤ 5/6 := by
  intro s h
  let o := unitObs s
  have hr := h.2.1
  have h₁ : H₁ o r = (475*r^3+30*r^2+12*r-2)/500 := by
    simp only [H₁,U,V,delta,o,unitObs,s]
    ring
  have h₂ : P o r * V o r * delta o - r * H₂ o r =
      (5*r-1)*(10*r-1)*(10*r^2+2*r+1)/5000 := by
    simp only [P,H₂,U,V,delta,o,unitObs,s]
    ring
  have hlo : 1/10 < r := by
    have hp : 0 < H₁ o r := h.2.2.2.1
    rw [h₁] at hp
    by_contra! hn
    have hsq : r^2 ≤ 1/100 := by nlinarith
    have hcb : r^3 ≤ 1/1000 := by nlinarith [mul_le_mul_of_nonneg_right hsq hr.le]
    linarith
  have hge : 1/5 ≤ r := by
    have hp : 0 ≤ P o r * V o r * delta o - r * H₂ o r :=
      sub_nonneg.mpr h.2.2.2.2.2.2
    rw [h₂] at hp
    by_contra! hn
    have hneg := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (show 5*r-1 < 0 by linarith)
        (show 0 < 10*r-1 by linarith)) (show 0 < 10*r^2+2*r+1 by positivity))
        (show (0 : ℝ) < 5000 by norm_num)
    exact hp.not_gt hneg
  rw [(gain_formulas s r h).2.2]
  exact (div_le_iff₀ (by positivity : 0 < 1+r)).mpr (by linarith)

theorem shared_example (z : ℝ) :
    let s : Ratios := ⟨21/20,51/50,9/10⟩
    let ok := fun r => admissible s r ∧ 20/27 < gain (liftCore s r) .A ∧
      1/2 < gain (liftCore s r) .B
    (∃ r u, ok r ∧ ok u ∧ 0 < z ∧ z <
      gain (liftCore s r) .C * gain (liftCore s u) .C) ↔ 0 < z ∧ z < 25/36 := by
  intro s ok
  constructor
  · rintro ⟨r,u,hr,hu,hz,hlt⟩
    have hpos := (gain_bounds _ (lift_admissible _ _ hu.1).1 .C).1
    have hprod := mul_le_mul (port_bound r hr.1) (port_bound u hu.1) hpos.le (by norm_num)
    exact ⟨hz,by linarith⟩
  · rintro ⟨hz,hlt⟩
    have h : ok (1/5) := by
      norm_num [ok,s,admissible,Regular,Allowed,gain,liftCore,core,recover,unitObs,
        delta,P,H₁,H₂,U,V,W]
    refine ⟨1/5,1/5,h,h,hz,?_⟩
    rw [(gain_formulas s _ h.1).2.2]
    linarith

end

end TriangleCoordinates
