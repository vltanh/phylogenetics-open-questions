module
public import ParsimonyTies.Columns
import Mathlib.Algebra.BigOperators.Fin
@[expose] public noncomputable section
namespace ParsimonyTies
open scoped Classical
open Finset

variable {n r k : ℕ}

namespace Observations
variable (O : Observations n r)

theorem test_support (x : DataSet n r (k+3)) (h : O.contrast.test k x ≠ 0) :
    O.pair (x 0) (x 1) ≠ 0 ∧ O.contrast.pivot (x 2) ≠ 0 ∧
      ∀ i, tail x i = O.base := by
  have eq : O.contrast.test k x = O.pair (x 0) (x 1) *
      (O.contrast.pivot (x 2) * ∏ i, O.contrast.anchor (tail x i)) := by
    simp only [Contrast.test,tensor,place,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      pair,tail]
    simp only [Fin.succ_zero_eq_one, show ((1 : Fin (k+2)).succ : Fin (k+3)) = 2 by rfl]
    ring
  rw [eq] at h
  have hz := right_ne_zero_of_mul h
  refine ⟨left_ne_zero_of_mul h,left_ne_zero_of_mul hz,fun i => ?_⟩
  by_contra bad
  apply right_ne_zero_of_mul hz
  exact prod_eq_zero (mem_univ i) (ite_eq_right bad)

theorem tied (T U : Graph n) (rep : O.realizes T) (res : O.restriction U)
    (hk : 0 < k) (x : DataSet n r (k+3)) (h : O.contrast.test k x ≠ 0) :
    score T x ≤ score U x := by
  obtain ⟨ne,piv,anc⟩ := O.test_support x h
  obtain ⟨u,v,hu,hv,diverge,same⟩ := O.decode _ _ ne
  obtain ⟨a,χ,ok⟩ := res
  have third : siteScore T (x 2) ≤ siteScore U (x 2) := by
    cases e : O.read (x 2) with
    | none => simp [contrast,entry,e] at piv
    | some t =>
      have plain : t.plain := by
        by_contra bad
        simp [contrast,entry,e,bad] at piv
      rw [rep.2 _ _ e]
      exact (ok _ _ e).resolve_right (fun g => g.1 plain)
  have total (V : Graph n) : score V x = siteScore V (x 0) + (siteScore V (x 1) +
      (siteScore V (x 2) + k * siteScore V O.base)) := by
    unfold score
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
    have z (i : Fin k) : x i.succ.succ.succ = O.base := anc i
    simp only [z,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rfl
  rw [total,total,rep.1,rep.2 _ _ hu,rep.2 _ _ hv,mul_one]
  have room := Nat.mul_le_mul_left k a
  have more (z : siteScore U O.base ≥ 2) : k+1 ≤ k * siteScore U O.base := by
    have := Nat.mul_le_mul_left k z
    omega
  rcases ok _ _ hu with lo|⟨_,ab,lo,fl⟩ <;> rcases ok _ _ hv with hi|⟨_,ab',hi,fr⟩
  · omega
  · have := more ab'; omega
  · have := more ab; omega
  exact (diverge (fl.symm.trans ((congrArg χ same).trans fr))).elim

end Observations
end ParsimonyTies
