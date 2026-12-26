module
public import SnpOracleNoise.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

private lemma joint (u : ℝ) (a b : Nucleotide) :
    (∑ r, (1/4:ℝ) * kernel u r a * kernel u r b) =
      (if a = b then (1-u)^2/4 else 0) + (1-(1-u)^2)/16 := by
  have entry (r : Nucleotide) :
      (1/4:ℝ) * kernel u r a * kernel u r b =
        (if r = a then (if r = b then (1-u)^2/4 else 0) else 0) +
        (if r = a then (1-u)*u/16 else 0) + (if r = b then (1-u)*u/16 else 0) +
        u^2/64 := by
    unfold kernel
    split_ifs <;> ring
  simp_rw [entry, sum_add_distrib]
  simp [Nucleotide]
  ring

private lemma parents (tau : ℝ) (F : Nucleotide → Nucleotide → ℝ) :
    (∑ r, ∑ a, ∑ b, (1/4:ℝ) * kernel tau r a * kernel tau r b * F a b) =
      (∑ a, (1-tau)^2/4 * F a a) +
      (1-(1-tau)^2) * (∑ a, ∑ b, (1/16:ℝ) * F a b) := by
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  have h (b : Nucleotide) :
      (∑ r, (1/4:ℝ) * kernel tau r a * kernel tau r b * F a b) =
        (if a = b then (1-tau)^2/4 * F a b else 0) +
        (1-(1-tau)^2) * (1/16 * F a b) := by
    rw [← sum_mul, joint]
    split_ifs <;> ring
  simp_rw [h, sum_add_distrib]
  simp

private lemma leaf_pair (lambda : ℝ) (x y : Nucleotide) :
    (∑ a, (1/4:ℝ) * kernel (1-lambda) a x * kernel (1-lambda) a y) =
      if x = y then (1+3*lambda^2)/16 else (1-lambda^2)/16 := by
  rw [joint]
  split_ifs <;> ring

private lemma decompose (alt : Bool) (tau lambda : ℝ) (x : Pattern) :
    rawMass alt tau lambda x =
      (∑ a, (1-tau)^2/4 * ∏ i, kernel (1-lambda) a (x i)) +
      (1-(1-tau)^2) *
        ((if x 0 = x (if alt then 2 else 1) then (1+3*lambda^2)/16 else (1-lambda^2)/16) *
        (if x (if alt then 1 else 2) = x 3 then (1+3*lambda^2)/16 else (1-lambda^2)/16)) := by
  unfold rawMass history
  rw [parents]
  congr 1
  · simp [parent]
  · congr 1
    rw [← leaf_pair, ← leaf_pair, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    cases alt <;> norm_num [Fin.prod_univ_succ, parent] <;> ring

private lemma levels (h l : ℝ) (hl : 0 ≤ l) (hh : l ≤ h)
    (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] :
    |(if A then h else l) * (if B then h else l) -
      (if C then h else l) * (if D then h else l)| =
      (if ¬ ((A ∨ B) ↔ (C ∨ D)) then h*l-l*l else 0) +
      (if ¬ ((A ∧ B) ↔ (C ∧ D)) then h*h-h*l else 0) := by
  have low := mul_le_mul_of_nonneg_right hh hl
  have high := mul_le_mul_of_nonneg_left hh (hl.trans hh)
  have wide := low.trans high
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
    simp [a, b, c, d, mul_comm l h, abs_of_nonneg (sub_nonneg.mpr low),
      abs_of_nonneg (sub_nonneg.mpr high), abs_of_nonneg (sub_nonneg.mpr wide),
      abs_of_nonpos (sub_nonpos.mpr low), abs_of_nonpos (sub_nonpos.mpr high),
      abs_of_nonpos (sub_nonpos.mpr wide)]

theorem raw_variation (tau lambda : ℝ) (ht : 0 < tau) (ht' : tau ≤ 1/2)
    (hl : 0 ≤ lambda) (hl' : lambda ≤ 1) :
    tv (rawMass false tau lambda) (rawMass true tau lambda) =
      (1 - (1-tau)^2) * (3/8) * lambda^2 * (3-lambda^2) := by
  let one (x : Pattern) := ¬ ((x 0 = x 1 ∨ x 2 = x 3) ↔ (x 0 = x 2 ∨ x 1 = x 3))
  let both (x : Pattern) := ¬ ((x 0 = x 1 ∧ x 2 = x 3) ↔ (x 0 = x 2 ∧ x 1 = x 3))
  let : DecidablePred one := fun x => by unfold one; infer_instance
  let : DecidablePred both := fun x => by unfold both; infer_instance
  have first : (univ.filter one).card = 120 := by unfold one; decide +kernel
  have second : (univ.filter both).card = 24 := by unfold both; decide +kernel
  let h := (1+3*lambda^2)/16
  let l := (1-lambda^2)/16
  have low : 0 ≤ l := by unfold l; nlinarith only [hl, hl']
  have high : l ≤ h := by unfold l h; linarith only [sq_nonneg lambda]
  have nn : 0 ≤ 1-(1-tau)^2 := by nlinarith only [ht, ht']
  have entry (x : Pattern) :
      |rawMass false tau lambda x - rawMass true tau lambda x| =
        (1-(1-tau)^2) * ((if one x then h*l-l*l else 0) +
          (if both x then h*h-h*l else 0)) := by
    rw [decompose, decompose, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg nn]
    exact congrArg _ (levels h l low high (x 0 = x 1) (x 2 = x 3) (x 0 = x 2) (x 1 = x 3))
  unfold tv
  simp_rw [entry]
  rw [← mul_sum, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
    first, second, nsmul_eq_mul, nsmul_eq_mul]
  unfold h l
  push_cast
  ring

end SnpOracleNoise
