module

public import HorizontalHybrid.Schedule

set_option autoImplicit false

@[expose] public section

namespace HorizontalHybrid
noncomputable section
open Finset

variable {K m r M : ℕ} {a L b w v u s t : ℝ} {x y : Parameters m r} {i : Fin 3}
  {p p' q q' : QRow}

lemma gap_nonneg (x y : Parameters m r) : 0 ≤ gap x y := by
  unfold gap
  positivity

lemma log_step (hb : 0 < b) (hu : b ≤ u) (hv : b ≤ v) (h : |u-v| ≤ w) :
    Real.log u - Real.log v ≤ Real.log (1+w/b) := by
  rw [← Real.log_div (hb.trans_le hu).ne' (hb.trans_le hv).ne']
  apply Real.log_le_log (div_pos (hb.trans_le hu) (hb.trans_le hv))
  calc
    u / v = 1 + (u-v) / v := by field_simp [ne_of_gt (hb.trans_le hv)];ring
    _ ≤ 1 + w / v := by gcongr;exact hb.le.trans hv;exact (le_abs_self _).trans h
    _ ≤ 1 + w / b := by
      have : 0 ≤ w := (abs_nonneg _).trans h
      gcongr

def summand (w p : ℝ) : ℝ := if w = 0 then 0 else w * Real.log (w/p)

lemma term_change (hw : 0 ≤ w) (hb : 0 < b) (hu : b ≤ u) (hv : b ≤ v)
    (h : |u-v| ≤ a) :
    |summand w u - summand w v| ≤ w * Real.log (1 + a / b) := by
  by_cases t : w = 0
  · simp [summand,t]
  have v' := log_step hb hu hv h
  have u' := log_step hb hv hu (show |v-u| ≤ a by rwa [abs_sub_comm])
  simp only [summand,t,ite_false,← mul_sub,abs_mul,abs_of_nonneg hw,
    Real.log_div t (hb.trans_le hu).ne',Real.log_div t (hb.trans_le hv).ne']
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith,by linarith⟩) hw

lemma sum_change {c : QuartetTable K} (law : CFCertificate K m r M a L)
    (hc : IsCF K c) (hx : InBox a L x) (hy : InBox a L y) (q : Fin K) :
    |(∑ i, summand (c q i) (law.cf x q i)) - ∑ i, summand (c q i) (law.cf y q i)| ≤
      Real.log (1+gap x y / floorCF M L) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => term_change (hc.1 q i) (floor_pos M L)
    (law.bounded x hx q i) (law.bounded y hy q i) (law.perturbation x y hx hy q i))).trans ?_
  rw [← sum_mul,hc.2,one_mul]

lemma score_change {c : QuartetTable K} (law : CFCertificate K m r M a L)
    (hc : IsCF K c) (hx : InBox a L x) (hy : InBox a L y) :
    |deviance K c (law.cf x) - deviance K c (law.cf y)| ≤
      100 * (K : ℝ) * Real.log (1+gap x y / floorCF M L) := by
  rw [deviance,deviance,← mul_sub,abs_mul,abs_of_pos (by norm_num : 0 < (100 : ℝ)),
    ← sum_sub_distrib,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun q _ => sum_change law hc hx hy q)).trans_eq (by simp)

lemma flatten_bound (K M : ℕ) (L : ℝ) (h : 0 ≤ w) :
    100 * (K : ℝ) * Real.log (1+w / floorCF M L) ≤
    300 * (K : ℝ) * Real.exp (6 * (M : ℝ) * L) * w := by
  have b : 0 ≤ w / floorCF M L := div_nonneg h (floor_pos _ _).le
  have g : Real.log (1+w / floorCF M L) ≤ w / floorCF M L := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1+w / floorCF M L)]
  apply (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ 100 * (K : ℝ))).trans_eq
  unfold floorCF
  rw [show -6 * (M : ℝ) * L = -(6 * (M : ℝ) * L) by ring,Real.exp_neg]
  field_simp
  ring

lemma score_lip {c : QuartetTable K} (law : CFCertificate K m r M a L)
    (hc : IsCF K c) (hx : InBox a L x) (hy : InBox a L y) :
    |deviance K c (law.cf x) - deviance K c (law.cf y)| ≤
      300 * (K : ℝ) * Real.exp (6 * (M : ℝ) * L) * gap x y :=
  (score_change law hc hx hy).trans (flatten_bound K M L (gap_nonneg x y))

end
end HorizontalHybrid
