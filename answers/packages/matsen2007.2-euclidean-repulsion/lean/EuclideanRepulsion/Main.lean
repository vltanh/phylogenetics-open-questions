import EuclideanRepulsion.Projection

set_option autoImplicit false

namespace EuclideanRepulsion

theorem source_bounds (r s u : ℝ) (h : Source r s u) :
    0 < A r s ∧ A r s < 1 ∧
    0 < C r s u ∧ C r s u < A r s ∧
    C r s u ≤ B r s u ∧ B r s u < 1 ∧ (A r s)^2 < 1 := by
  rcases h with ⟨hr,hr1,hs,hs1,hu,hu1⟩
  have ha : 0 < r*s := mul_pos hr hs
  have ha1 : r*s < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hr1) hs]
  have hc : 0 < u*r*s := by positivity
  have hca : u*r*s < r*s := by
    nlinarith [mul_pos (sub_pos.mpr hu1) ha]
  have hcb : u*r*s ≤ u*(r^2+s^2)/2 := by
    nlinarith [mul_nonneg hu.le (sq_nonneg (r-s))]
  have hm0 : 0 < (r^2+s^2)/2 := by positivity
  have hm1 : (r^2+s^2)/2 < 1 := by nlinarith
  have hb1 : u*((r^2+s^2)/2) < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hu1) hm0]
  dsimp [A, B, C]
  exact ⟨ha,ha1,hc,hca,hcb,by nlinarith,by nlinarith⟩

theorem contrast_budget (r s u : ℝ) (h : Source r s u) (hm : Moderate r s) :
    2*(B r s u-C r s u)^2 < (C r s u)^2/2 := by
  rcases h with ⟨hr,hr1,hs,hs1,hu,hu1⟩
  have hc : 0 < C r s u := by dsimp [C]; positivity
  have hd : 0 ≤ B r s u-C r s u := by
    dsimp [B, C]
    nlinarith [mul_nonneg hu.le (sq_nonneg (r-s))]
  have hbound : 2*(B r s u-C r s u) < C r s u := by
    have hp := mul_pos hu (sub_pos.mpr hm)
    dsimp [Moderate] at hm
    dsimp [B, C]
    nlinarith
  have hp := mul_pos (sub_pos.mpr hbound) (show 0 < C r s u+2*(B r s u-C r s u) by linarith)
  nlinarith

theorem cubic_injective (D v w : ℝ) (hD : D < 1) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (heq : cubic D v = cubic D w) : v = w := by
  have hc : 0 < v^2+v*w+w^2+1-D := by
    nlinarith [sq_nonneg v, sq_nonneg w, mul_nonneg hv hw]
  have hp : (v-w)*(v^2+v*w+w^2+1-D) = 0 := by
    dsimp [cubic] at heq
    nlinarith
  have hz : v-w = 0 := (mul_eq_zero.mp hp).resolve_right (ne_of_gt hc)
  linarith

theorem cubic_root (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hab : a ≤ b) (hb1 : b < 1) :
    ∃ v, a ≤ v ∧ v < 1 ∧ cubic (a^2) v = b := by
  have hD : a^2 < 1 := by nlinarith
  have hf : Continuous (fun v : ℝ => cubic (a^2) v) := by
    unfold cubic
    fun_prop
  have hstart : cubic (a^2) a = a := by dsimp [cubic]; ring
  have hend : b < cubic (a^2) 1 := by dsimp [cubic]; nlinarith
  have hm : b ∈ Set.Icc (cubic (a^2) a) (cubic (a^2) 1) := by
    exact ⟨by simpa [hstart] using hab, hend.le⟩
  rcases intermediate_value_Icc ha1.le hf.continuousOn hm with ⟨v,hv,hroot⟩
  have hv1 : v < 1 := by
    rcases lt_or_eq_of_le hv.2 with hlt | heq
    · exact hlt
    · rw [heq] at hroot
      linarith
  exact ⟨v,hv.1,hv1,hroot⟩

theorem source_true (r s u : ℝ) (h : Source r s u) (hm : Moderate r s)
    (hBA : B r s u ≤ A r s) :
    Certified (A r s) (B r s u) (C r s u) ((A r s)^2)
      (A r s) ((B r s u+C r s u)/2) := by
  rcases source_bounds r s u h with ⟨ha,ha1,hc,hca,hcb,hb1,hD⟩
  have hB : 0 < B r s u := hc.trans_le hcb
  have hw : 0 < (B r s u+C r s u)/2 := by positivity
  have hwv : (B r s u+C r s u)/2 < A r s := by linarith
  have hroot : cubic ((A r s)^2) (A r s) = A r s := by dsimp [cubic]; ring
  have heval : uniformLoss (A r s) (B r s u) (C r s u) ((A r s)^2)
      (A r s) ((B r s u+C r s u)/2) = (B r s u-C r s u)^2 := by
    dsimp [uniformLoss]
    ring
  have hbudget := contrast_budget r s u h hm
  have hC : (B r s u-C r s u)^2 < (C r s u)^2/2 := by
    nlinarith [sq_nonneg (B r s u-C r s u)]
  apply global_projection _ _ _ _ _ _ ha ha1 hw hwv hD hroot rfl
  · rw [heval]
    nlinarith
  · rw [heval]
    nlinarith
  · rw [heval]
    exact hC

theorem source_false (r s u v : ℝ) (h : Source r s u) (hm : Moderate r s)
    (hAB : A r s ≤ B r s u) (hav : A r s ≤ v) (hv1 : v < 1)
    (hroot : cubic ((A r s)^2) v = B r s u) :
    Certified (B r s u) (A r s) (C r s u) ((A r s)^2)
      v ((A r s+C r s u)/2) := by
  rcases source_bounds r s u h with ⟨ha,ha1,hc,hca,hcb,hb1,hD⟩
  have hv : 0 < v := ha.trans_le hav
  have hw : 0 < (A r s+C r s u)/2 := by positivity
  have hwv : (A r s+C r s u)/2 < v := by linarith
  have hmin := uniform_min (B r s u) (A r s) (C r s u) ((A r s)^2)
    (A r s) (C r s u) v ((A r s+C r s u)/2) ha.le hv.le hD hroot rfl
  have hs := switch_identity (A r s) (B r s u) (C r s u) ((A r s)^2)
    (A r s) (C r s u)
  have heval : uniformLoss (A r s) (B r s u) (C r s u) ((A r s)^2)
      (A r s) (C r s u) = 2*(B r s u-C r s u)^2 := by
    dsimp [uniformLoss]
    ring
  have hneg : 4*(A r s-C r s u)*(A r s-B r s u) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hW : uniformLoss (B r s u) (A r s) (C r s u) ((A r s)^2)
      v ((A r s+C r s u)/2) ≤ 2*(B r s u-C r s u)^2 := by
    linarith
  have hbudget := contrast_budget r s u h hm
  have hC : uniformLoss (B r s u) (A r s) (C r s u) ((A r s)^2)
      v ((A r s+C r s u)/2) < (C r s u)^2/2 := hW.trans_lt hbudget
  apply global_projection _ _ _ _ _ _ hv hv1 hw hwv hD hroot rfl
  · nlinarith
  · nlinarith
  · exact hC

theorem phase_diagram (r s u : ℝ) (h : Source r s u) (hm : Moderate r s) :
    (B r s u ≤ A r s →
      Certified (A r s) (B r s u) (C r s u) ((A r s)^2)
        (A r s) ((B r s u+C r s u)/2)) ∧
    (A r s ≤ B r s u →
      ∃ v, A r s ≤ v ∧
        Certified (B r s u) (A r s) (C r s u) ((A r s)^2)
          v ((A r s+C r s u)/2)) := by
  constructor
  · exact source_true r s u h hm
  · intro hAB
    rcases source_bounds r s u h with ⟨ha,ha1,hc,hca,hcb,hb1,hD⟩
    rcases cubic_root (A r s) (B r s u) ha ha1 hAB hb1 with ⟨v,hav,hv1,hroot⟩
    exact ⟨v,hav,source_false r s u v h hm hAB hav hv1 hroot⟩

theorem phase_boundary (r s u : ℝ) (hr : 0 < r) (hs : 0 < s) :
    A r s < B r s u ↔ 2*r*s/(r^2+s^2) < u := by
  have hden : 0 < r^2+s^2 := by positivity
  rw [div_lt_iff₀ hden]
  dsimp [A, B]
  constructor <;> intro h <;> nlinarith

theorem data_dependent_true (r s u : ℝ) (h : Source r s u)
    (hBA : B r s u ≤ A r s)
    (hsmall : (B r s u-C r s u)^2 < (C r s u)^2/2) :
    Certified (A r s) (B r s u) (C r s u) ((A r s)^2)
      (A r s) ((B r s u+C r s u)/2) := by
  rcases source_bounds r s u h with ⟨ha,ha1,hc,hca,hcb,hb1,hD⟩
  have hB : 0 < B r s u := hc.trans_le hcb
  have hw : 0 < (B r s u+C r s u)/2 := by positivity
  have hwv : (B r s u+C r s u)/2 < A r s := by linarith
  have hroot : cubic ((A r s)^2) (A r s) = A r s := by dsimp [cubic]; ring
  have heval : uniformLoss (A r s) (B r s u) (C r s u) ((A r s)^2)
      (A r s) ((B r s u+C r s u)/2) = (B r s u-C r s u)^2 := by
    dsimp [uniformLoss]
    ring
  apply global_projection _ _ _ _ _ _ ha ha1 hw hwv hD hroot rfl
  · rw [heval]
    nlinarith
  · rw [heval]
    nlinarith
  · rw [heval]
    exact hsmall

theorem data_dependent_false (r s u v : ℝ) (h : Source r s u)
    (hAB : A r s ≤ B r s u) (hav : A r s ≤ v) (hv1 : v < 1)
    (hroot : cubic ((A r s)^2) v = B r s u)
    (hsmall : uniformLoss (B r s u) (A r s) (C r s u) ((A r s)^2)
      v ((A r s+C r s u)/2) < (C r s u)^2/2) :
    Certified (B r s u) (A r s) (C r s u) ((A r s)^2)
      v ((A r s+C r s u)/2) := by
  rcases source_bounds r s u h with ⟨ha,ha1,hc,hca,hcb,hb1,hD⟩
  have hv : 0 < v := ha.trans_le hav
  have hw : 0 < (A r s+C r s u)/2 := by positivity
  have hwv : (A r s+C r s u)/2 < v := by linarith
  apply global_projection _ _ _ _ _ _ hv hv1 hw hwv hD hroot rfl
  · nlinarith
  · nlinarith
  · exact hsmall

theorem rational_example :
    Certified (B (4/5) (2/5) (124587/128000))
      (A (4/5) (2/5)) (C (4/5) (2/5) (124587/128000))
      ((A (4/5) (2/5))^2) (3/8) (252587/800000) := by
  have h : Source (4/5) (2/5) (124587/128000) := by norm_num [Source]
  have hm : Moderate (4/5) (2/5) := by norm_num [Moderate]
  have hc := source_false (4/5) (2/5) (124587/128000) (3/8) h hm
    (by norm_num [A, B]) (by norm_num [A]) (by norm_num)
    (by norm_num [A, B, cubic])
  convert hc using 1 <;> norm_num [A, C]

theorem cross_swap (x y z D : ℝ) (t : Edges) :
    loss x y z D ⟨t.a,t.b,t.d,t.c,t.e⟩ = loss x z y D t := by
  dsimp [loss, pairLoss]
  ring

end EuclideanRepulsion
