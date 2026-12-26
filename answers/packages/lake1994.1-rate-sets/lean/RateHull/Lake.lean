module
public import RateHull.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RateHull
open Finset
open scoped Classical

theorem ratio {f a b : ℝ} (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) :
    lake f a b = -Real.log (f / Real.sqrt (a*b)) := by
  rw [Real.log_div hf.ne' (Real.sqrt_pos.2 (mul_pos ha hb)).ne',
    Real.log_sqrt (mul_pos ha hb).le,Real.log_mul ha.ne' hb.ne']
  unfold lake
  ring

theorem join {k : Type} [Fintype k] [DecidableEq k] (F G B : Matrix k k ℝ)
    (p : 0 < F.det) (q : 0 < G.det) (h : 0 < B.det) (a c : ℝ) :
    lake (F * B⁻¹ * G).det a c = lake F.det a B.det + lake G.det B.det c := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  unfold lake
  rw [Real.log_mul (mul_pos p (inv_pos.mpr h)).ne' q.ne',
    Real.log_mul p.ne' (inv_pos.mpr h).ne',Real.log_inv]
  ring

theorem path {ι E : Type} [Fintype ι] (w d : ι → ℝ) (edge : E → ι → ℝ)
    (P : Finset E) (h : ∀ i, d i = ∑ e ∈ P, edge e i) :
    mix w d = ∑ e ∈ P, mix w (edge e) := by
  simp only [mix,h,Finset.mul_sum]
  exact sum_comm

theorem quartet {ι : Type} [Fintype ι] (w a b c d e : ι → ℝ)
    (pos : ∀ i, 0 ≤ w i) (good : ∀ i, 0 ≤ e i)
    (active : ∃ i, 0 < w i ∧ 0 < e i) :
    mix w (a+b) + mix w (c+d) < mix w (a+c+e) + mix w (b+d+e) ∧
    mix w (a+c+e) + mix w (b+d+e) = mix w (a+d+e) + mix w (b+c+e) := by
  have he : 0 < ∑ i, w i * e i := by
    obtain ⟨i,hi,ei⟩ := active
    exact sum_pos' (fun i _ => mul_nonneg (pos i) (good i)) ⟨i,mem_univ _,mul_pos hi ei⟩
  simp only [mix,Pi.add_apply,mul_add,sum_add_distrib]
  constructor <;> linarith

theorem remove {k : Type} [Fintype k] (F V Q : Matrix k k ℝ) (p : ℝ) (lt : p < 1)
    (observed : F = p • Q + (1-p) • V) :
    (1-p)⁻¹ • (F - p • Q) = V := by
  rw [observed,add_sub_cancel_left,inv_smul_smul₀ (sub_pos.mpr lt).ne']

theorem increasing {ι : Type} [Fintype ι] (w r : ι → ℝ)
    (pos : ∀ i, 0 ≤ w i) (rate : ∀ i, 0 ≤ r i)
    (active : ∃ i, 0 < w i ∧ 0 < r i) : StrictMono (entry w r) := by
  intro s t h
  obtain ⟨i,hi,ri⟩ := active
  exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.le (rate j))) (pos j))
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h ri)) hi⟩

theorem recovered {I : Type} [Fintype I] (m : ℝ → ℝ) (inv : ℝ → ℝ)
    (recover : Function.LeftInverse inv m) (eigen : I → ℝ) (t : ℝ) :
    -(∑ i, inv (m (t * eigen i))) = -t * ∑ i, eigen i := by
  simp only [show ∀ x, inv (m x) = x from recover, ← mul_sum, neg_mul]

end RateHull
