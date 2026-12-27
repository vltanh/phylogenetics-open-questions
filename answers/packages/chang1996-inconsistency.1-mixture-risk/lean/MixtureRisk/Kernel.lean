module
public import MixtureRisk.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X : Type} [Fintype X] [Nonempty X]

theorem alphabet_pos (X : Type) [Fintype X] [Nonempty X] : 0 < q X := by
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem row_law (m : ℝ) (hm : m ∈ Set.Icc (0:ℝ) 1) (a : X) :
    law (K m a) := by
  have hq := alphabet_pos X
  constructor
  · intro b
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hm.2) hq.le) (ite_nonneg hm.1 le_rfl)
  · simp only [K, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
      mem_univ, ite_true]
    change q X * ((1-m)/q X) + m = 1
    rw [mul_div_cancel₀ _ hq.ne', sub_add_cancel]

theorem row_pos (m : ℝ) (hm : m ∈ Set.Ico (0:ℝ) 1) (a b : X) :
    0 < K m a b := by
  exact add_pos_of_pos_of_nonneg (div_pos (sub_pos.mpr hm.2) (alphabet_pos X))
    (ite_nonneg hm.1 le_rfl)

theorem factor_pos (X : Type) [Fintype X] [Nonempty X] (m : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) :
    0 < D m X := by
  have h := mul_pos (alphabet_pos X) hm.1
  exact div_pos h (mul_pos (sub_pos.mpr hm.2) (by linarith only [h,hm.2]))

theorem overlap (t m : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (a z : X) :
    pull t m a z = if a=z then 1 else 1-D m X*(t-m) := by
  have hq := alphabet_pos X
  have h := sub_pos.mpr hm.2
  have hd : 0 < 1+(q X-1)*m := by linarith only [h,mul_pos hq hm.1]
  have diag (r : ℝ) : K r a a = (1+(q X-1)*r)/q X := by
    simp only [K, ite_true]
    field_simp
    ring
  let d := q X*(t-m)/((1-m)*(1+(q X-1)*m))
  have ratio (b : X) : K t a b / K m a b =
      (1-t)/(1-m) + if a=b then d else 0 := by
    by_cases e : a = b
    · subst b
      rw [diag,diag,ite_eq_left rfl]
      unfold d
      field_simp
      ring
    · simp only [K,e, ite_false,add_zero]
      field_simp
  have eq : pull t m a z = (1-t)/(1-m) + K m z a * d := by
    unfold pull
    have row := (row_law m ⟨hm.1.le,hm.2.le⟩ z).2
    simp only [mul_comm (K t a _), mul_div_assoc, ratio, mul_add, mul_ite, mul_zero,
      sum_add_distrib, ← sum_mul, row, one_mul, sum_ite_eq, mem_univ, ite_true]
  rw [eq]
  by_cases e : a = z
  · subst z
    rw [ite_eq_left rfl,diag]
    unfold d
    generalize hz : 1+(q X-1)*m = z' at hd ⊢
    field_simp
    subst z'
    ring
  · rw [ite_eq_right e]
    simp only [K, Ne.symm e, ite_false, add_zero]
    unfold d D
    generalize hz : 1+(q X-1)*m = z' at hd ⊢
    field_simp
    subst z'
    ring

end MixtureRisk
