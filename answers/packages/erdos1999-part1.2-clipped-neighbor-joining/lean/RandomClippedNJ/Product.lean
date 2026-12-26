module
public import RandomClippedNJ.Bits
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem bitLaw {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    (∀ x, 0 ≤ bitMass p x) ∧ ∑ x, bitMass p x = 1 := by
  constructor
  · exact fun x => prod_nonneg fun i _ =>
      ite_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)
  · have h := Fintype.prod_sum (κ := fun _ : I => Bool)
      (fun i b => if b then p i else 1 - p i)
    unfold bitMass
    rw [← h]
    apply prod_eq_one
    intro i _
    simp

theorem orthogonal {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ) (i j : I) :
    ∑ x, bitMass p x * (centered p i x * centered p j x) =
      if i = j then p i * (1-p i) else 0 := by
  let M (k : I) (b : Bool) := if b then p k else 1 - p k
  let g (r k : I) (b : Bool) :=
    if k = r then (if b then (1:ℝ) else 0) - p k else 1
  have factor (r : I) (x : I → Bool) : ∏ k, g r k (x k) = centered p r x := by
    simp [g,centered]
  have h := Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun k b => M k b * (g i k b * g j k b))
  simp only [prod_mul_distrib,factor] at h
  change ∑ x : I → Bool, (∏ k, M k (x k)) * (centered p i x * centered p j x) = _
  rw [← h]
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl, prod_eq_single i]
    · simp [M,g]
      ring
    · intro k _ ne
      simp [M,g,ne]
    · simp
  · rw [ite_eq_right eq]
    apply prod_eq_zero (mem_univ i)
    simp [M,g,eq]
    ring

theorem bitShift {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ) (i : I)
    (q : ℝ) (F : (I → Bool) → ℝ) :
    (bitMean (Function.update p i q) F - bitMean p F) * (p i * (1-p i)) =
      (q - p i) * ∑ x, bitMass p x * (F x * centered p i x) := by
  unfold bitMean
  rw [← sum_sub_distrib,sum_mul,mul_sum]
  refine sum_congr (by ext; simp) fun x _ => ?_
  have same :
      (∏ j ∈ univ.erase i, if x j then Function.update p i q j else 1 - Function.update p i q j) =
      ∏ j ∈ univ.erase i, if x j then p j else 1 - p j := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold bitMass centered
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i),
    Function.update_self, same]
  cases x i <;> simp <;> ring

end RandomClippedNJ
