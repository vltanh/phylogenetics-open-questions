module
public import MixtureRisk.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

private theorem mean_exp_pos (w R : I → ℝ) (hw : law w) (j : I) (wj : 0 < w j) (s : ℝ) :
    0 < mean w (fun i => Real.exp (-R i*s)) := by
  exact sum_pos' (fun i _ => mul_nonneg (hw.1 i) (Real.exp_pos _).le)
    ⟨j, mem_univ _, mul_pos wj (Real.exp_pos _)⟩

theorem rate_interval (w R : I → ℝ) (hw : law w) (hr : ∀ i, 0 ≤ R i)
    (j : I) (wj : 0 < w j) (pj : 0 < R j) (b : ℝ) (hb : 0 < b) :
    mean w (fun i => Real.exp (-R i*b)) ∈ Set.Ioo (0:ℝ) 1 := by
  refine ⟨mean_exp_pos w R hw j wj b, ?_⟩
  calc
    _ < ∑ i, w i := by
      apply sum_lt_sum
      · intro i _
        exact mul_le_of_le_one_right (hw.1 i) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hr i)) hb.le))
      · refine ⟨j, mem_univ _, ?_⟩
        exact mul_lt_of_lt_one_right wj (Real.exp_lt_one_iff.mpr
          (mul_neg_of_neg_of_pos (neg_neg_of_pos pj) hb))
    _ = 1 := hw.2

theorem rate_cov (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    0 < cov w (fun a => Real.exp (-R a*b)) (fun a => Real.exp (-R a*d)) := by
  have dec (a c : I) (hac : R a ≤ R c) (x : ℝ) (hx : 0 < x) :
      Real.exp (-R c*x) ≤ Real.exp (-R a*x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hac) hx.le)
  have strict (x : ℝ) (hx : 0 < x) : 0 < Real.exp (-R i*x) - Real.exp (-R j*x) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg lt) hx))
  refine positive_cov w _ _ hw ?_ i j wi wj (mul_pos (strict b hb) (strict d hd))
  intro a c
  rcases le_total (R a) (R c) with h | h
  · exact mul_nonneg (sub_nonneg.mpr (dec a c h b hb)) (sub_nonneg.mpr (dec a c h d hd))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (dec c a h b hb)) (sub_nonpos.mpr (dec c a h d hd))

theorem pairing (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (s b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    let L := fun x : ℝ => mean w (fun a => Real.exp (-R a*x))
    L (s+b)*L (s+d) < L s * L (s+b+d) := by
  intro L
  have hs : 0 < L s := mean_exp_pos w R hw i wi s
  let v := fun a => w a * Real.exp (-R a*s) / L s
  have hv : law v := by
    refine ⟨fun a => div_nonneg (mul_nonneg (hw.1 a) (Real.exp_pos _).le) hs.le, ?_⟩
    unfold v
    rw [← sum_div]
    exact div_self hs.ne'
  have pos (a : I) (ha : 0 < w a) : 0 < v a := div_pos (mul_pos ha (Real.exp_pos _)) hs
  have shift (x : ℝ) : mean v (fun a => Real.exp (-R a*x)) = L (s+x) / L s := by
    simp only [v, L, mean, div_mul_eq_mul_div, ← sum_div, mul_add, Real.exp_add, mul_assoc]
  have h := rate_cov v R hv i j (pos i wi) (pos j wj) lt b d hb hd
  have both (a : I) : Real.exp (-R a*b) * Real.exp (-R a*d) = Real.exp (-R a*(b+d)) := by
    rw [mul_add, Real.exp_add]
  simp only [cov, both, shift, ← add_assoc, sub_pos, div_mul_div_comm,
    div_lt_div_iff₀ (mul_pos hs hs) hs] at h
  rw [← mul_assoc (L (s+b+d)), mul_comm (L (s+b+d)) (L s)] at h
  exact lt_of_mul_lt_mul_right h hs.le

end MixtureRisk
