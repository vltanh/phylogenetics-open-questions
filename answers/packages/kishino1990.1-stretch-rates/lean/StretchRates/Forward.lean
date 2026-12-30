module
public import StretchRates.Emissions
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I : Type} [Fintype I] {A : Type}

theorem switch_law (w : I → ℝ) (b : ℝ) (hw : Law w)
    (lo : 0 ≤ b) (hi : b ≤ 1) (i : I) : Law (switch w b i) := by
  constructor
  · intro j
    have hb := sub_nonneg.mpr hi
    have hj := hw.1 j
    exact add_nonneg (by split <;> simp [lo]) (mul_nonneg hb hj)
  · simp [switch,sum_add_distrib,← mul_sum,hw.2]

theorem predict (w p : I → ℝ) (b : ℝ) (i : I) :
    ∑ j, switch w b i j * p j = b * p i + (1-b) * mean w p := by
  simp [switch,add_mul,sum_add_distrib,ite_mul,mean,mul_assoc,mul_sum]

theorem push (w p x : I → ℝ) (b : ℝ) (j : I) :
    update w b p x j = ∑ i, p i * x i * switch w b i j := by
  simp only [update,mean,switch,mul_add,sum_add_distrib,mul_ite,mul_zero]
  rw [sum_ite_eq',ite_eq_left (mem_univ _),← sum_mul]
  ring

theorem forward_exact (w : I → ℝ) (b : ℝ) (p : I → ℝ) (xs : List (I → ℝ)) :
    forward w b p xs = mean p (paths w b xs) := by
  induction xs generalizing p with
  | nil => simp [forward,mean,paths]
  | cons x xs ih =>
    rw [forward,ih,mean,mean]
    simp only [push,sum_mul,paths,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem match_model (w : I → ℝ) (b : ℝ) (hw : Law w)
    (a : A → ℝ) (xs : List A) :
    score w b (fun _ => a) xs = (xs.map a).prod := by
  have h (i : I) : paths w b (xs.map fun x (_ : I) => a x) i = (xs.map a).prod := by
    induction xs generalizing i with
    | nil => simp [paths]
    | cons x xs ih =>
      rw [List.map_cons,paths,predict,ih]
      simp only [mean,ih,← sum_mul,hw.2,List.map_cons,List.prod_cons]
      ring
  unfold score
  rw [forward_exact,mean]
  simp only [h,← sum_mul,hw.2,one_mul]

theorem paths_mass [Fintype A] (w : I → ℝ) (b : ℝ)
    (e : I → A → ℝ) (laws : ∀ i, Law (e i)) (xs : List (I → ℝ)) (i : I) :
    ∑ x : A, paths w b ((fun j => e j x) :: xs) i =
      ∑ j, switch w b i j * paths w b xs j := by
  simp only [paths,← sum_mul,(laws i).2,one_mul]

end StretchRates
