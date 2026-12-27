import GlobalPruning.Relaxation

namespace GlobalPruning
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

 theorem prune_add_smul (L : Finset α) (x v : Weight α) (c : ℝ) :
    prune L (x + c • v) = prune L x + c • prune L v := by
  ext t
  by_cases ht : t.Nonempty
  · simp only [prune, PiLp.toLp_apply, ht, if_true, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s ∩ L = t <;> simp [hs]
  · simp [prune, ht]

 theorem local_ladder_subset : ladder 1 ⊆ localSupport := by decide
 theorem local_support_laminar : Laminar localSupport := by unfold Laminar; decide
 theorem local_support_nonempty : ∅ ∉ localSupport := by decide

 theorem localBase_isTree : IsTree localBase :=
  indicator_isTree local_support_laminar local_support_nonempty

 theorem localPerturbed_active : active localPerturbed = localSupport := by
  ext s
  by_cases hs : s ∈ localSupport <;> by_cases hf : s ∈ ladder 1 <;>
    norm_num [active, localPerturbed, hs, hf]

 theorem localPerturbed_isTree : IsTree localPerturbed := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ localSupport <;> by_cases hf : s ∈ ladder 1 <;>
      norm_num [localPerturbed, hs, hf]
  · norm_num [localPerturbed, local_support_nonempty]
  · simpa only [localPerturbed_active] using local_support_laminar

 theorem local_sameOrthant : SameOrthant localBase localPerturbed := by
  simpa only [SameOrthant, localBase, active_indicator, localPerturbed_active,
    Finset.union_self] using local_support_laminar

 theorem localPerturbed_eq :
    localPerturbed = localBase + (1 / 6 : ℝ) • indicator (ladder 1) := by
  ext s
  by_cases hs : s ∈ localSupport
  · by_cases hf : s ∈ ladder 1 <;>
      norm_num [localPerturbed, localBase, indicator, hs, hf]
  · have hf : s ∉ ladder 1 := fun h => hs (local_ladder_subset h)
    simp [localPerturbed, localBase, indicator, hs, hf]

 theorem local_distance : bhv localBase localPerturbed = Real.sqrt 2 / 6 := by
  rw [bhv_sameOrthant localBase_isTree localPerturbed_isTree local_sameOrthant,
    localPerturbed_eq, dist_eq_norm]
  have he : localBase - (localBase + (1 / 6 : ℝ) • indicator (ladder 1)) =
      -((1 / 6 : ℝ) • indicator (ladder 1)) := by abel
  rw [he, norm_neg, norm_smul, norm_indicator, ladder_card]
  norm_num <;> ring

 theorem local_residual_formula (t : Finset (Fin 3)) :
    prune (ladderRetained 1) localPerturbed t -
      prune (ladderRetained 1) localBase t =
      if t = {0} then (1 / 3 : ℝ) else 0 := by
  rw [localPerturbed_eq, prune_add_smul]
  rw [prune_indicator_single _ {0} (Finset.singleton_nonempty _) (ladder_restriction 1)]
  by_cases ht : t = {0}
  · subst t; norm_num [ladder_card]
  · norm_num [ht, ladder_card]

 theorem local_projected_residual :
    |prune (ladderRetained 1) localPerturbed {0} -
      prune (ladderRetained 1) localBase {0}| = (1 / 3 : ℝ) := by
  rw [localPerturbed_eq, prune_add_smul]
  rw [prune_indicator_single _ {0} (Finset.singleton_nonempty _) (ladder_restriction 1)]
  norm_num [ladder_card]

/-- The target is a fully resolved three-taxon tree with lengths 2,1,1. -/
 theorem local_target_formula (t : Finset (Fin 3)) :
    prune (ladderRetained 1) localBase t =
      if t = {0} then 2 else
      if t = {2} ∨ t = ladderRetained 1 then 1 else 0 := by
  rw [localBase, prune_on_support _ (indicator localSupport) localSupport
    (by intro s hs; simp [indicator, hs]) t]
  have hL : ladderRetained 1 = ({0, 2} : Finset (Fin 3)) := by decide
  rw [hL]
  by_cases h0 : t = {0}
  · subst t
    norm_num [fiber, localSupport, indicator] <;> norm_cast <;> decide
  · by_cases h2 : t = {2}
    · subst t
      norm_num [fiber, localSupport, indicator, h0] <;> norm_cast <;> decide
    · by_cases hL' : t = ({0, 2} : Finset (Fin 3))
      · subst t
        norm_num [fiber, localSupport, indicator, h0] <;> norm_cast <;> decide
      · by_cases he : t = ∅
        · subst t
          simp [fiber, localSupport, indicator, h0, h2, hL']
        · simp [fiber, localSupport, indicator, h0, h2, hL', he,
            Ne.symm h0, Ne.symm h2, Ne.symm hL', Ne.symm he]

 theorem local_target_minimum (t : Finset (Fin 3))
    (ht : prune (ladderRetained 1) localBase t ≠ 0) :
    1 ≤ prune (ladderRetained 1) localBase t := by
  rw [local_target_formula] at ht ⊢
  split_ifs at * <;> norm_num at *

/-- Exact four-taxon counterexample to an unscaled neighborhood inclusion,
strictly inside one orthant and below the stated small-radius threshold. -/
 theorem local_neighborhood_obstruction :
    IsTree localBase ∧ IsTree localPerturbed ∧ SameOrthant localBase localPerturbed ∧
      bhv localBase localPerturbed < (1 / 4 : ℝ) ∧
      ¬ Relaxed (ladderRetained 1) (prune (ladderRetained 1) localBase)
          (1 / 4 : ℝ) localPerturbed ∧
      (∀ t, prune (ladderRetained 1) localBase t ≠ 0 →
        2 * (1 / 4 : ℝ) < prune (ladderRetained 1) localBase t) := by
  refine ⟨localBase_isTree, localPerturbed_isTree, local_sameOrthant, ?_, ?_, ?_⟩
  · rw [local_distance]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith
  · intro h
    have hr := h.2 {0}
    rw [local_projected_residual] at hr
    norm_num at hr
  · intro t ht
    have h := local_target_minimum t ht
    linarith

end GlobalPruning
