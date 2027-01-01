module

public import NNISPRGap.Prune
public import NNISPRGap.Resample

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

private theorem swap_edge_weight {E : Type} [Fintype E] (a : E → ℝ) (p : ℝ)
    (z : E → Letter) (i : E) (t : Letter) :
    massAt a z * change p t =
      massAt (Function.update a i p) (Function.update z i t) * change (a i) (z i) := by
  have hrest :
      (∏ j ∈ Finset.univ.erase i,
        change (Function.update a i p j) (Function.update z i t j)) =
        ∏ j ∈ Finset.univ.erase i, change (a j) (z j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  unfold massAt
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hrest, Function.update_self,
    Function.update_self, mul_right_comm]

theorem change_edge {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    (i : E) (p : ℝ) (h : (E → Letter) → ℝ) :
    (∑ z, massAt a z * ∑ t, change p t * h (Function.update z i t)) =
      ∑ z, massAt (Function.update a i p) z * h z := by
  let swap (u : (E → Letter) × Letter) :=
    (Function.update u.1 i u.2, u.1 i)
  have hinv : Function.Involutive swap := by
    rintro ⟨z, t⟩
    simp [swap]
  calc
    _ = ∑ z, ∑ t, massAt (Function.update a i p) z * change (a i) t * h z := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (hinv.toPerm swap) _ _ ?_
      rintro ⟨z, t⟩
      exact congrArg (· * h (Function.update z i t)) (swap_edge_weight a p z i t)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, (change_valid (ha i)).1.2, mul_one]

theorem sum_increments (p r : ℝ) (h : Letter → ℝ) :
    (∑ u, change p u * ∑ v, change r v * h (u + v)) = ∑ t, change (merged p r) t * h t := by
  norm_num [Letter, change, merged, Fintype.sum_prod_type, Fin.sum_univ_two,
    Prod.ext_iff, Prod.mk_add_mk]
  ring

theorem merged_range {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (3/4))
    (hr : r ∈ Set.Icc (0:ℝ) (3/4)) :
    max p r ≤ merged p r ∧ merged p r ≤ min (3/4) (p+r) := by
  unfold merged
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · linarith only [mul_nonneg (sub_nonneg.mpr hp.2) hr.1]
  · linarith only [mul_nonneg hp.1 (sub_nonneg.mpr hr.2)]
  · linarith only [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hr.2)]
  · linarith only [mul_nonneg hp.1 hr.1]

end NNISPRGap
