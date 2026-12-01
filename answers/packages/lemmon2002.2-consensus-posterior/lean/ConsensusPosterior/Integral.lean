import ConsensusPosterior.Likelihood

noncomputable section
open scoped BigOperators

namespace ConsensusPosterior

@[fun_prop] theorem continuous_transition (a b : Base) :
    Continuous (fun x : ℝ => transition x a b) := by
  unfold transition
  split_ifs <;> fun_prop

private theorem integrate_sum2_factor (l u : ℝ)
    (A B : Base → Base → ℝ) (f : Base → Base → ℝ → ℝ)
    (hf : ∀ a b, Continuous (f a b)) :
    (∫ x in l..u, ∑ a : Base, ∑ b : Base, A a b*f a b x*B a b) =
      ∑ a : Base, ∑ b : Base, A a b*(∫ x in l..u, f a b x)*B a b := by
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    · intro b hb
      exact ((continuous_const.mul (hf a b)).mul continuous_const).intervalIntegrable _ _
  · intro a ha
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun b hb =>
      (continuous_const.mul (hf a b)).mul continuous_const)


private theorem average_sum2_factor (l u : ℝ)
    (A B : Base → Base → ℝ) (f : Base → Base → ℝ → ℝ)
    (hf : ∀ a b, Continuous (f a b)) :
    averageOn l u (fun x => ∑ a : Base, ∑ b : Base, A a b*f a b x*B a b) =
      ∑ a : Base, ∑ b : Base, A a b*averageOn l u (f a b)*B a b := by
  unfold averageOn
  rw [integrate_sum2_factor l u A B f hf]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

private theorem integrate_slot4 (l u : ℝ) (k0 k1 k2 k3 : Base → Base → ℝ) (s : Fin 4 → Base) :
    averageOn l u (fun x => treeKernel k0 k1 k2 k3 (transition x) s) =
      treeKernel k0 k1 k2 k3  (meanTransitionOn l u) s := by
  simpa [treeKernel, meanTransitionOn, averageOn, mul_assoc] using
    average_sum2_factor l u
      (fun a b => (1/4:ℝ)*k0 a b*k1 a (s 0)*k2 a (s 1)*k3 b (s 2))
      (fun _ _ => 1) (fun _ b x => transition x b (s 3))
      (fun _ b => continuous_transition b (s 3))

private theorem integrate_slot3 (l u : ℝ) (k0 k1 k2 k4 : Base → Base → ℝ) (s : Fin 4 → Base) :
    averageOn l u (fun x => treeKernel k0 k1 k2 (transition x) k4 s) =
      treeKernel k0 k1 k2 (meanTransitionOn l u) k4 s := by
  simpa [treeKernel, meanTransitionOn, averageOn, mul_assoc] using
    average_sum2_factor l u
      (fun a b => (1/4:ℝ)*k0 a b*k1 a (s 0)*k2 a (s 1))
      (fun _ b => k4 b (s 3)) (fun _ b x => transition x b (s 2))
      (fun _ b => continuous_transition b (s 2))

private theorem integrate_slot2 (l u : ℝ) (k0 k1 k3 k4 : Base → Base → ℝ) (s : Fin 4 → Base) :
    averageOn l u (fun x => treeKernel k0 k1 (transition x) k3 k4 s) =
      treeKernel k0 k1 (meanTransitionOn l u) k3 k4 s := by
  simpa [treeKernel, meanTransitionOn, averageOn, mul_assoc] using
    average_sum2_factor l u
      (fun a b => (1/4:ℝ)*k0 a b*k1 a (s 0))
      (fun _ b => k3 b (s 2)*k4 b (s 3)) (fun a _ x => transition x a (s 1))
      (fun a _ => continuous_transition a (s 1))

private theorem integrate_slot1 (l u : ℝ) (k0 k2 k3 k4 : Base → Base → ℝ) (s : Fin 4 → Base) :
    averageOn l u (fun x => treeKernel k0 (transition x) k2 k3 k4 s) =
      treeKernel k0 (meanTransitionOn l u) k2 k3 k4 s := by
  simpa [treeKernel, meanTransitionOn, averageOn, mul_assoc] using
    average_sum2_factor l u (fun a b => (1/4:ℝ)*k0 a b)
      (fun a b => k2 a (s 1)*k3 b (s 2)*k4 b (s 3))
      (fun a _ x => transition x a (s 0)) (fun a _ => continuous_transition a (s 0))

private theorem integrate_slot0 (l u : ℝ) (k1 k2 k3 k4 : Base → Base → ℝ) (s : Fin 4 → Base) :
    averageOn l u (fun x => treeKernel (transition x) k1 k2 k3 k4 s) =
      treeKernel (meanTransitionOn l u) k1 k2 k3 k4 s := by
  simpa [treeKernel, meanTransitionOn, averageOn, mul_assoc] using
    average_sum2_factor l u (fun _ _ => (1/4:ℝ))
      (fun a b => k1 a (s 0)*k2 a (s 1)*k3 b (s 2)*k4 b (s 3))
      (fun a b x => transition x a b) continuous_transition

theorem raw_box_evidence_eq (l u : ℝ) (s : Fin 4 → Base) :
    rawBoxEvidence l u s = boxEvidence l u s := by
  have hp (x0 x1 x2 x3 x4 : ℝ) : pruning ![x0,x1,x2,x3,x4] s =
      treeKernel (transition x0) (transition x1) (transition x2)
        (transition x3) (transition x4) s := by
    simp [pruning, treeKernel]
  simp_rw [rawBoxEvidence, hp, integrate_slot4, integrate_slot3,
    integrate_slot2, integrate_slot1, integrate_slot0]
  rfl

theorem raw_box_eq_pruning {l u : ℝ} (hlu : l ≠ u) (s : Fin 4 → Base) :
    rawBoxEvidence l u s = pruning (fun _ => (l+u)/2) s := by
  rw [raw_box_evidence_eq, box_evidence_eq_pruning hlu]

theorem raw_evidence_eq (s : Fin 4 → Base) : rawEvidence s = evidence s := by
  simpa [rawBoxEvidence, averageOn, rawEvidence, boxEvidence, meanTransitionOn,
    evidence, meanTransition] using raw_box_evidence_eq 0 1 s

theorem raw_integrated_posterior :
    rawEvidence splitPattern / (rawEvidence splitPattern + 2*rawEvidence crossPattern) = 31/53 := by
  simp only [raw_evidence_eq]
  exact integrated_posterior

end ConsensusPosterior
