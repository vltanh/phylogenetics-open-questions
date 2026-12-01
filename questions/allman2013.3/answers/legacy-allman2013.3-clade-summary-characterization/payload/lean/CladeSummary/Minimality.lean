import CladeSummary.Hinges

namespace CladeSummary

noncomputable section

theorem hinge_family_reconstructs (n : ℕ) :
    HasLinearHingeReconstruction n (n - 3)
      (fun d T => hinge d (T.mrcaDepth 0 1)) := by
  classical
  refine ⟨fun _ => 0, fun _ _ => 0, fun d j => if d = j then 1 else 0, ?_⟩
  intro μ hμ hc d
  simp [hingeMoment, depthMean, ite_mul]

/-- Any linear reconstruction must distinguish all n-3 actual-tree ambiguity
directions. This bound concerns linear scalar features and linear recovery. -/
theorem linear_augmentation_lower_bound (n m : ℕ) (F : Fin m → Tree → ℝ)
    (h : HasLinearHingeReconstruction n m F) : n - 3 ≤ m := by
  classical
  rcases h with ⟨c, b, A, hrec⟩
  have hdual (e d : Fin (n - 3)) :
      (∑ j : Fin m, A d j * featureGap n m F e j) =
        (if e = d then 1 else 0 : ℝ) / 3 := by
    let r := n - (e.val + 4)
    have he : e.val + 4 ≤ n := by have := e.isLt; omega
    have hn : e.val + r + 4 = n := by dsimp [r]; omega
    have hcp : Complete n (positiveLaw e.val r) := by
      exact (congrArg (fun k => Complete k (positiveLaw e.val r)) hn) ▸ positive_complete e.val r
    have hcn : Complete n (negativeLaw e.val r) := by
      exact (congrArg (fun k => Complete k (negativeLaw e.val r)) hn) ▸ negative_complete e.val r
    have hp := hrec (positiveLaw e.val r) (uniformThree_law _) hcp d
    have hq := hrec (negativeLaw e.val r) (uniformThree_law _) hcn d
    have hcl :
        (∑ C ∈ (Finset.range n).powerset, b d C * cladeProbability (positiveLaw e.val r) C) =
          ∑ C ∈ (Finset.range n).powerset, b d C * cladeProbability (negativeLaw e.val r) C := by
      simp_rw [witness_same_clades]
    have hg := witness_hinge_gap e.val r d.val
    have hval : (e.val = d.val) ↔ e = d := Fin.ext_iff.symm
    simp only [hval] at hg
    change (∑ j : Fin m, A d j *
      (mean (positiveLaw e.val r) (F j) - mean (negativeLaw e.val r) (F j))) = _
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    linarith
  have hli : LinearIndependent ℝ (featureGap n m F) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv d
    have hz (j : Fin m) : (∑ e : Fin (n - 3), v e * featureGap n m F e j) = 0 := by
      have h := congrFun hv j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hzero : (∑ j : Fin m, A d j *
        (∑ e : Fin (n - 3), v e * featureGap n m F e j)) = 0 := by
      simp_rw [hz]
      simp
    have heval : (∑ j : Fin m, A d j *
        (∑ e : Fin (n - 3), v e * featureGap n m F e j)) = v d / 3 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        (∑ e : Fin (n - 3), ∑ j : Fin m, A d j * (v e * featureGap n m F e j)) =
            ∑ e : Fin (n - 3), v e * (∑ j : Fin m, A d j * featureGap n m F e j) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = v d / 3 := by
          simp_rw [hdual]
          simp [div_eq_mul_inv, mul_ite]
    linarith
  have hdim := hli.fintype_card_le_finrank
  simpa only [Fintype.card_fin, Module.finrank_fin_fun] using hdim

end

end CladeSummary
