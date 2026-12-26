module
public import SkeletonLaw.Average
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SkeletonLaw
open Finset Real Filter Topology
open scoped Classical

theorem oneStep (x : ℝ) (hx : 0 ≤ x) : |(1-x) - exp (-x)| ≤ x^2 := by
  have lo : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have hi := add_one_le_exp x
  have p : exp (-x) * exp x = 1 := by rw [← exp_add,neg_add_cancel,exp_zero]
  rw [abs_of_nonpos (sub_nonpos.mpr lo)]
  apply le_of_mul_le_mul_right _ (show 0 < 1+x by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hi (exp_pos (-x)).le,pow_nonneg hx 3]

theorem prodBound {I : Type*} (s : Finset I) (u b e : I → ℝ)
    (unit : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) (pos : ∀ i ∈ s, 0 ≤ b i)
    (err : ∀ i ∈ s, |u i - (1 - b i)| ≤ e i) :
    |(∏ i ∈ s, u i) - exp (-(∑ i ∈ s, b i))| ≤ ∑ i ∈ s, (e i + b i^2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a := unit i (mem_insert_self _ _)
    have d := pos i (mem_insert_self _ _)
    have h := ih (fun j hj => unit j (mem_insert_of_mem hj))
      (fun j hj => pos j (mem_insert_of_mem hj)) (fun j hj => err j (mem_insert_of_mem hj))
    have q := (abs_sub_le _ _ _).trans
      (add_le_add (err i (mem_insert_self _ _)) (oneStep (b i) d))
    have l : exp (-(∑ j ∈ s, b j)) ≤ 1 := exp_le_one_iff.mpr
      (neg_nonpos.mpr (sum_nonneg fun j hj => pos j (mem_insert_of_mem hj)))
    rw [prod_insert hi,sum_insert hi,sum_insert hi,neg_add,exp_add]
    apply le_trans (abs_sub_le _ (u i * exp (-(∑ j ∈ s, b j))) _)
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg a.1,abs_of_pos (exp_pos _),add_comm]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) l).trans q)
      ((mul_le_of_le_one_left (abs_nonneg _) a.2).trans h)

theorem expGap (x y : ℝ) (p : 0 ≤ x) (q : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x-y| := by
  have h (a b : ℝ) (pa : 0 ≤ a) : exp (-a) - exp (-b) ≤ |a-b| := by
    have f := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
    rw [← exp_add,show -a+(a-b) = -b by ring] at f
    have r := mul_le_mul_of_nonneg_left (neg_le_abs (a-b)) (exp_pos (-a)).le
    have d := mul_le_of_le_one_left (abs_nonneg (a-b))
      (exp_le_one_iff.mpr (neg_nonpos.mpr pa))
    linarith
  rw [abs_le]
  have t := h y x q
  rw [abs_sub_comm] at t
  exact ⟨by linarith,h x y p⟩

end SkeletonLaw
