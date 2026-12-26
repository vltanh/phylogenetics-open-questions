module
public import SokalDrop.Defs
import Mathlib.Tactic

public noncomputable section
namespace SokalDrop

theorem covariance_insufficient :
    (∀ i, (cross i).1 ^ 2 + (cross i).2 ^ 2 = 1 ∧ (square i).1 ^ 2 + (square i).2 ^ 2 = 1) ∧
    moments cross = (0,0,2,0,2) ∧ moments square = (0,0,2,0,2) ∧
    (Finset.univ.filter (fun i => (cross i).1 = 0)).card = 2 ∧
    (Finset.univ.filter (fun i => (square i).1 = 0)).card = 0 := by
  have hr : gridRadius ^ 2 = 1/2 := by rw [gridRadius, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hn : gridRadius ≠ 0 := by intro h; norm_num [h] at hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [cross,square,hr]
  · norm_num [moments, cross, Fin.sum_univ_succ]
  · norm_num [moments, square, Fin.sum_univ_succ]
    nlinarith [hr]
  · have he : Finset.univ.filter (fun i => (cross i).1 = 0) = {1,3} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      fin_cases i <;> norm_num [cross]
    rw [he]
    decide
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases i <;> norm_num [square,hn]

end SokalDrop
