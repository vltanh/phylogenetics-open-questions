module

public import ReconciliationUncertainty.Noise

@[expose] public noncomputable section

namespace ReconciliationUncertainty

open ReconciliationUncertainty.Tree Finset

private lemma evidence_root_clade {α : Type} [DecidableEq α] (G : Tree α) :
    support G ∈ clades G := by
  cases G with
  | leaf x => simp [support, leaves, clades, localSplits]
  | node a b => simp [clades, localSplits, support, leaves]

theorem noisy_evidence {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (p : Finset α → Finset α → ℝ) (I : Finset α → ℝ)
    (trees : List (Tree α)) (L : Finset α)
    (valid : ∀ G ∈ trees, (leaves G).Nodup ∧ support G = L)
    (leafValue : ∀ x, I {x} = callWeight panel test observed s f {x})
    (pos : ∀ G ∈ trees, ∀ C ∈ clades G, 0 < I C)
    (priorNonneg : ∀ G ∈ trees, 0 ≤ splitProduct p G)
    (priorNorm : (trees.map (splitProduct p)).sum = 1)
    (postNorm : (trees.map (splitProduct
      (posteriorSplit p (callWeight panel test observed s f) I))).sum = 1) :
    let P : Law α := trees.map fun G => (splitProduct p G, G)
    let Q : Law α := trees.map fun G =>
      (splitProduct (posteriorSplit p (callWeight panel test observed s f) I) G, G)
    let likelihood := callLikelihood panel test observed s f
    let mass := avg P likelihood
    0 < mass ∧ mass = absentLikelihood panel observed f * I L ∧
      Q = P.map (fun t => (t.1 * likelihood t.2 / mass, t.2)) ∧
      (∀ t ∈ Q, 0 ≤ t.1) ∧ (Q.map Prod.fst).sum = 1 := by
  intro P Q likelihood mass
  let q := posteriorSplit p (callWeight panel test observed s f) I
  let D := absentLikelihood panel observed f * I L
  have ht : ∃ G, G ∈ trees := by
    cases trees with
    | nil => simp at priorNorm
    | cons t ts => exact ⟨t, List.mem_cons_self⟩
  obtain ⟨G₀, h₀⟩ := ht
  have hL := pos G₀ h₀ _ (evidence_root_clade G₀)
  rw [(valid G₀ h₀).2] at hL
  have hD : 0 < D :=
    mul_pos (call_likelihood_ratio panel test observed s f sensitivity falsePositive G₀).1 hL
  have factor (G : Tree α) (hG : G ∈ trees) :
      splitProduct q G = splitProduct p G * likelihood G / D := by
    have eq := noisy_tree_posterior panel test observed s f sensitivity falsePositive
      p I G (valid G hG).1 leafValue (pos G hG)
    rw [(valid G hG).2] at eq
    exact eq
  have mass_eq : mass = D := by
    calc
      mass = (trees.map fun G => D * splitProduct q G).sum := by
        unfold mass avg P
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro G hG
        rw [factor _ hG, mul_div_cancel₀ _ hD.ne']
        rfl
      _ = D * (trees.map (splitProduct q)).sum := List.sum_map_mul_left _ _ _
      _ = D := by rw [show (trees.map (splitProduct q)).sum = 1 from postNorm, mul_one]
  refine ⟨mass_eq.symm ▸ hD, mass_eq, ?_, ?_, ?_⟩
  · unfold P Q
    rw [List.map_map, mass_eq]
    apply List.map_congr_left
    intro G hG
    exact Prod.ext (factor G hG) rfl
  · intro t ht
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp ht
    change 0 ≤ splitProduct q G
    rw [factor _ hG]
    exact div_nonneg (mul_nonneg (priorNonneg G hG)
      (call_likelihood_ratio panel test observed s f sensitivity falsePositive G).2.1.le) hD.le
  · unfold Q
    rw [List.map_map]
    exact postNorm

theorem singleton_evidence {α ι : Type} [DecidableEq α] (panel : Finset ι)
    (test : ι → Finset α) (observed : ι → Bool) (s f : ι → ℝ)
    (sensitivity : ∀ i ∈ panel, 0 < s i ∧ s i < 1)
    (falsePositive : ∀ i ∈ panel, 0 < f i ∧ f i < 1)
    (x : α) :
    0 < callLikelihood panel test observed s f (leaf x) ∧
      callLikelihood panel test observed s f (leaf x) =
        absentLikelihood panel observed f * callWeight panel test observed s f {x} := by
  obtain ⟨ha, hl, eq⟩ :=
    call_likelihood_ratio panel test observed s f sensitivity falsePositive (leaf x)
  refine ⟨hl, ?_⟩
  rw [mul_comm, ← div_eq_iff ha.ne']
  simpa [clades, leaves, localSplits] using eq

end ReconciliationUncertainty
