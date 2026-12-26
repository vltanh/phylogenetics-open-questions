import ConcordanceAlpha.Sampler

namespace ConcordanceAlpha

open MeasureTheory Set

lemma topologyModel_valid (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j) :
    Valid (topologyModel m t p L) := by
  intro g
  constructor
  · exact mul_nonneg (hp (g 0)).le (Finset.prod_nonneg fun i _ => hL i (g i))
  · intro s hs
    simp only [topologyModel, List.mem_ofFn] at hs
    obtain ⟨i, rfl⟩ := hs
    exact hp (g i.succ)

lemma freshCount_eq_zero {ss : List UrnStep}
    (h : ∀ s ∈ ss, s.previous ≠ 0) : freshCount ss = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      have hs := h s (by simp)
      have ht := ih (fun x hx => h x (by simp [hx]))
      simp [freshCount, UrnStep.fresh, hs, ht]

theorem common_support_exponent_zero (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hsupport : ∃ j, ∀ i, 0 < L i j) :
    MinimumExponent (topologyModel m t p L) 0 := by
  classical
  refine ⟨fun _ _ => Nat.zero_le _, ?_⟩
  obtain ⟨j, hj⟩ := hsupport
  refine ⟨fun _ => j, ?_, ?_⟩
  · exact mul_pos (hp j) (Finset.prod_pos fun i _ => hj i)
  · apply freshCount_eq_zero
    intro s hs
    simp only [topologyModel, List.mem_ofFn] at hs
    obtain ⟨i, rfl⟩ := hs
    apply Nat.ne_of_gt
    change 0 < (Finset.univ.filter (fun x : Fin (m + 1) => x.val < i.val + 1 ∧ True)).card
    apply Finset.card_pos.mpr
    refine ⟨0, ?_⟩
    simp

/-- Specialization of the complete criterion to the original finite likelihood matrix. -/
theorem data_posterior_integrable_iff (m t d : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hm : MinimumExponent (topologyModel m t p L) d)
    (h : ℝ → ℝ) (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * DataEvidence m t p L a) (Ioi 0) ↔
      IntegrableOn (fun a => h a * a ^ d) (Ioc 0 1) ∧ IntegrableOn h (Ioi 1) := by
  exact posterior_integrable_iff (topologyModel_valid m t p L hp hL) hm h hh hn

/-- In particular, strictly positive phylogenetic likelihoods preserve every hyperprior defect. -/
theorem common_support_propriety (m t : ℕ) (p : Fin (t + 1) → ℝ)
    (L : Fin (m + 1) → Fin (t + 1) → ℝ)
    (hp : ∀ j, 0 < p j) (hL : ∀ i j, 0 ≤ L i j)
    (hsupport : ∃ j, ∀ i, 0 < L i j)
    (h : ℝ → ℝ) (hh : Measurable h) (hn : ∀ a : ℝ, 0 < a → 0 ≤ h a) :
    IntegrableOn (fun a => h a * DataEvidence m t p L a) (Ioi 0) ↔
      IntegrableOn h (Ioi 0) := by
  exact exponent_zero_propriety (topologyModel_valid m t p L hp hL)
    (common_support_exponent_zero m t p L hp hL hsupport) h hh hn

/-- Pairwise concordance above its independent baseline has a simple concentration coordinate. -/
theorem normalized_pairwise_concordance (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    ((1 + a * b) / (1 + a) - b) / (1 - b) = 1 / (1 + a) := by
  have h₁ : 1 + a ≠ 0 := by linarith
  have h₂ : 1 - b ≠ 0 := by linarith
  field_simp [h₁, h₂]
  <;> ring

end ConcordanceAlpha
