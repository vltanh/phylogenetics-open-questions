module
public import RandomClippedNJ.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomClippedNJ
open Finset Filter
open scoped Classical

theorem binary_mgf_bound (s : ℕ) :
    binaryMGF (1 / (100 * ((s : ℝ) + 1) ^ 2)) s ≤ 2 := by
  let t := 1 / (100 * ((s : ℝ) + 1) ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have scale : t * ((s : ℝ) + 1) ^ 2 = 1 / 100 := by
    unfold t
    field_simp
  have small : t ≤ 1 / 100 := by
    rw [← scale]
    exact le_mul_of_one_le_right ht.le (one_le_pow₀ (by simp))
  have he := Real.exp_bound_div_one_sub_of_interval ht.le (by linarith : t < 1)
  have hw (j : ℕ) (hj : j ≤ s) :
      3 * t * ((j : ℝ) + 1) ≤ 1 ∧ (3 * t * ((j : ℝ) + 1)) ^ 2 ≤ t := by
    have quad : (3 * t * ((j : ℝ) + 1)) ^ 2 ≤ t := calc
      _ ≤ (3 * t * ((s : ℝ) + 1)) ^ 2 := by gcongr
      _ = 9 * t * (t * ((s : ℝ) + 1) ^ 2) := by ring
      _ ≤ t := by rw [scale]; linarith
    exact ⟨by nlinarith only [quad, small], quad⟩
  have mgf (j : ℕ) (hj : j ≤ s) :
      0 ≤ binaryMGF t j ∧ binaryMGF t j ≤ 1 + 3 * t * ((j : ℝ) + 1) := by
    induction j with
    | zero =>
      rw [binaryMGF]
      refine ⟨(Real.exp_pos _).le, he.trans ?_⟩
      rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left small ht.le]
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨nonneg, upper⟩ := ih hj'
      obtain ⟨linear, quad⟩ := hw j hj'
      rw [binaryMGF]
      refine ⟨by positivity, ?_⟩
      calc
        _ ≤ (1 / (1 - t)) * (1 + (1 + 3 * t * ((j : ℝ) + 1))^2) / 2 := by
          gcongr
          exact (Real.exp_pos t).le.trans he
        _ ≤ _ := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div,
            div_le_iff₀ (by linarith : 0 < 1 - t)]
          push_cast
          nlinarith only [quad, ht, mul_le_mul_of_nonneg_left linear ht.le,
            mul_le_mul_of_nonneg_left small ht.le]
  exact (mgf s le_rfl).2.trans (by linarith only [(hw s le_rfl).1])

theorem favorable_gap_count (good : Finset (Equiv.Perm (Fin 5)))
    (hgood : ∀ p, p ∈ good ↔ isGoodGapOrder p) :
    good.card = 8 := by
  have h : good = (permsOfFinset (univ : Finset (Fin 5))).filter (fun p =>
      (∀ j : Fin 5, 1 ≤ j.val → j.val ≤ 3 →
        (p j).val < (p 0).val ∧ (p j).val < (p 4).val) ∧
      ((p 2).val < (p 1).val ∨ (p 2).val < (p 3).val)) := by
    ext p
    simp only [hgood, isGoodGapOrder, mem_filter, mem_perms_of_finset_iff, mem_univ,
      implies_true, true_and]
  rw [h]
  decide +kernel

end RandomClippedNJ
