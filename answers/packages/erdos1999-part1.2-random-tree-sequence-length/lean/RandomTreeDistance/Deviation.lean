module
public import RandomTreeDistance.Law
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

private lemma sign_mgf (p f : X → ℝ) (hp : law p) (hf : ∀ x, |f x| = 1)
    (r s : ℝ) (hr : avg p f = r) (hb : |r| ≤ 1) (hs : |s| ≤ 1/2) :
    avg p (fun x => Real.exp (s*(f x-r))) ≤ Real.exp (s^2) := by
  calc
    _ ≤ avg p (fun x => (1 + s^2) + (s - 2*s^2*r)*(f x-r)) := by
      apply hp.mono
      intro x
      have hx : |s*(f x-r)| ≤ 1 := by
        rw [abs_mul]
        have b := abs_sub (f x) r
        rw [hf x] at b
        exact (mul_le_mul hs (show |f x-r| ≤ 2 by linarith) (abs_nonneg _) (by norm_num)).trans
          (by norm_num)
      have sq : (f x)^2 = 1 := by rw [← sq_abs, hf]; norm_num
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
      linarith only [h, congrArg (fun y => s^2*y) sq, sq_nonneg (s*r)]
    _ = s^2 + 1 := by
      rw [avg_add, hp.const, avg_mul, avg_sub, hr, hp.const]
      ring
    _ ≤ _ := Real.add_one_le_exp _

theorem signed_deviation (p f : X → ℝ) (hp : law p) (hf : ∀ x, |f x| = 1)
    (r : ℝ) (hr : avg p f = r) (hb : |r| ≤ 1)
    (δ σ : ℝ) (hd : 0 ≤ δ) (du : δ ≤ 1) (hs : |σ| = 1)
    (k : ℕ) (hk : 0 < k) :
    avg (iid p k) (fun ω => Real.exp ((k:ℝ) * (δ/2 * (σ * ((∑ i, f (ω i)) / k - r)) - δ^2/2)))
      ≤ Real.exp (-(k:ℝ) * δ^2 / 4) := by
  let s := δ/2*σ
  have hs' : |s| = δ/2 := by
    unfold s
    rw [abs_mul,hs,mul_one,abs_of_nonneg (by positivity : 0 ≤ δ/2)]
  have hsq : s^2 = (δ/2)^2 := by rw [← sq_abs,hs']
  let F := fun x => Real.exp (s*(f x-r))
  have mgf : avg p F ≤ Real.exp (s^2) :=
    sign_mgf p f hp hf r s hr hb (by rw [hs']; linarith)
  have pos : 0 ≤ avg p F :=
    sum_nonneg fun x _ => mul_nonneg (hp.1 x) (Real.exp_pos _).le
  have eq (ω : Fin k → X) :
      Real.exp ((k:ℝ) * (δ/2 * (σ * ((∑ i, f (ω i)) / k - r)) - δ^2/2)) =
      Real.exp (-(k:ℝ)*δ^2/2) * ∏ i, F (ω i) := by
    unfold F
    rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum, sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have kp : (k:ℝ) ≠ 0 := by positivity
    unfold s
    field_simp
    ring
  simp_rw [eq]
  rw [avg_mul, avg_prod]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos mgf k) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, hsq]
  congr 1
  ring

theorem log_accuracy (y d a : ℝ) (ha : 0 < a)
    (err : |y - Real.exp (-d)| ≤ min 1 a * Real.exp (-d) / 20) :
    0 < y ∧ |-Real.log y - d| ≤ a / 16 := by
  let r := Real.exp (-d)
  have rp : 0 < r := Real.exp_pos _
  have near : |y/r - 1| ≤ min 1 a / 20 := by
    rw [div_sub_one rp.ne', abs_div, abs_of_pos rp, div_le_iff₀ rp]
    exact err.trans_eq (by unfold r; ring)
  have tight : |y/r - 1| ≤ a / 20 := near.trans (by gcongr; exact min_le_right _ _)
  have hi : |y/r - 1| ≤ 1 / 20 := near.trans (by gcongr; exact min_le_left _ _)
  have lower : 19/20 ≤ y/r := by linarith only [(abs_le.mp hi).1]
  have yp : 0 < y := by linarith only [(le_div_iff₀ rp).mp lower,rp]
  refine ⟨yp,?_⟩
  have pos := div_pos yp rp
  have low := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at low
  have inv : (y/r)⁻¹ ≤ 1 + a/16 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    linarith only [(abs_le.mp tight).1,mul_le_mul_of_nonneg_left lower ha.le, ha]
  have high := Real.log_le_sub_one_of_pos pos
  have logeq : Real.log (y/r) = Real.log y + d := by
    rw [Real.log_div yp.ne' rp.ne']
    unfold r
    rw [Real.log_exp,sub_neg_eq_add]
  rw [abs_le]
  constructor <;> linarith only [ha,low,inv,high,logeq,(abs_le.mp tight).2]

end RandomTreeDistance
