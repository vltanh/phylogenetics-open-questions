import CertifiedSelection.Main

/-! Source-reviewed proof draft; no compilation or kernel acceptance claimed. -/

namespace CertifiedSelectionChallenge

open CertifiedSelection
open scoped BigOperators

theorem path_mass_monotone :
    ∀ {E : Type*} (paths : Finset (List E)) (f g : E → ℝ),
      (∀ e, 0 ≤ f e) → (∀ e, f e ≤ g e) → pathMass paths f ≤ pathMass paths g := by
  exact CertifiedSelection.path_mass_monotone

theorem envelope_sound :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ)
      (tree : IndexTree) (h : ℕ),
      (∀ i e, 0 ≤ f i e) → h ∈ members tree →
      pathMass paths (f h) ≤ pathMass paths (coefficientEnvelope f tree) := by
  exact CertifiedSelection.envelope_sound

theorem optimistic_rank_sound :
    ∀ (s : ℕ → ℝ) (i j least : ℕ) (upper : ℝ),
      s j ≤ upper → least ≤ j → BeforeBound (s i) upper i least → RankedBefore s i j := by
  exact CertifiedSelection.optimistic_rank_sound

theorem minimum_id_lower :
    ∀ (tree : IndexTree) (h : ℕ), h ∈ members tree → minimumId tree ≤ h := by
  exact CertifiedSelection.minimum_id_lower

theorem top_k_certificate :
    ∀ (universe selected : Finset ℕ) (s : ℕ → ℝ) (k : ℕ)
      (upper : ℕ → ℝ) (least : ℕ → ℕ),
      selected ⊆ universe → selected.card = k →
      (∀ j ∈ universe, j ∉ selected → s j ≤ upper j ∧ least j ≤ j) →
      (∀ i ∈ selected, ∀ j ∈ universe, j ∉ selected →
        BeforeBound (s i) (upper j) i (least j)) → TopK universe selected s k := by
  exact CertifiedSelection.top_k_certificate

theorem normalization_cancels :
    ∀ {E : Type*} (selected : Finset ℕ) (mass : ℕ → ℝ)
      (count : ℕ → E → ℝ) (Z : ℝ) (A B : Finset E),
      0 < Z →
      (normalizedObjective selected mass count Z A ≤ normalizedObjective selected mass count Z B ↔
        consensusObjective selected mass count A ≤ consensusObjective selected mass count B) := by
  exact CertifiedSelection.normalization_cancels

theorem training_counts :
    motifCounts rowsA1 = ⟨20, 15, 15⟩ ∧
    motifCounts rowsA2 = ⟨20, 9, 1⟩ ∧
    motifCounts rowsB = ⟨20, 9, 11⟩ ∧
    motifCounts rowsA = ⟨40, 24, 16⟩ ∧
    motifCounts rowsRight = ⟨40, 18, 22⟩ ∧
    motifCounts rowsRoot = ⟨80, 42, 38⟩ := by
  exact CertifiedSelection.training_counts

theorem training_score_formulas :
    ∀ t : ℕ,
      trainedScore (motifCounts rowsRoot) t = rootScore t ∧
      trainedScore (motifCounts rowsA) t = leftScore t ∧
      trainedScore (motifCounts rowsRight) t = rightScore t ∧
      trainedScore (motifCounts rowsA1) t = hiddenScore t ∧
      trainedScore (motifCounts rowsA2) t = otherLeftScore t ∧
      trainedScore (motifCounts rowsB) t = rightLeafScore t := by
  exact CertifiedSelection.training_score_formulas

theorem root_dominates_visible :
    ∀ t : ℕ, leftScore t < rootScore t ∧ rightScore t < rootScore t ∧
      rightLeafScore t < rootScore t ∧ otherLeftScore t < rootScore t := by
  exact CertifiedSelection.root_dominates_visible

theorem right_branch_preferred :
    ∀ t : ℕ, 0 < t → leftScore t < rightScore t := by
  exact CertifiedSelection.right_branch_preferred

theorem hidden_beats_root :
    ∀ t : ℕ, 3 ≤ t → rootScore t < hiddenScore t := by
  exact CertifiedSelection.hidden_beats_root

theorem strict_greedy_failure :
    ∀ t : ℕ, 3 ≤ t →
      earlyStopScore t = rootScore t ∧ hierarchicalScore t = rootScore t ∧
        rootScore t < hiddenScore t := by
  exact CertifiedSelection.strict_greedy_failure

theorem greedy_ratio :
    ∀ t : ℕ, rootScore t / hiddenScore t = 4 * (1677 / 3136 : ℝ) ^ t := by
  exact CertifiedSelection.greedy_ratio

theorem replicated_branch_preferred :
    ∀ k t : ℕ, 0 < k → 0 < t →
      (40 * (k : ℝ)) * replicatedLeftBase k ^ t <
        (40 * (k : ℝ)) * replicatedRightBase k ^ t := by
  exact CertifiedSelection.replicated_branch_preferred

theorem pair_probability_bound :
    ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q ≤ 1 → p * q ≤ 1 / 4 := by
  exact CertifiedSelection.pair_probability_bound

theorem visible_score_bound :
    ∀ (k t : ℕ) (n p q : ℝ), 0 ≤ n → n ≤ 80 * (k : ℝ) →
      0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      n * (p * q) ^ t ≤ 80 * (k : ℝ) * (1 / 4 : ℝ) ^ t := by
  exact CertifiedSelection.visible_score_bound

theorem fixed_k_loss_bound :
    ∀ (k R t : ℕ) (visible : ℝ), 0 < k → 0 < R → 6 * k * R ≤ t →
      visible ≤ 80 * (k : ℝ) * (1 / 4 : ℝ) ^ t →
      (R : ℝ) * visible < hiddenScore t := by
  exact CertifiedSelection.fixed_k_loss_bound

theorem early_trace_subset :
    ∀ (tree : TrainingTree) (t : ℕ) (incumbent : ℝ) (c : Counts),
      c ∈ earlyVisited t incumbent tree → c ∈ greedyVisited t tree := by
  exact CertifiedSelection.early_trace_subset

theorem copies_realize :
    ∀ k : ℕ, 0 < k → ∃ shape : CopyShape, copies shape = k := by
  exact CertifiedSelection.copies_realize

theorem replicated_tree_failure :
    ∀ (shape : CopyShape) (R t : ℕ), 0 < R → 6 * copies shape * R ≤ t →
      (leafModels (copiedBlock ⟨20, 15, 15⟩ shape)).length = copies shape ∧
      (∀ c ∈ leafModels (copiedBlock ⟨20, 15, 15⟩ shape), trainedScore c t = hiddenScore t) ∧
      (∀ c ∈ greedyVisited t (replicatedFamily shape), (R : ℝ) * trainedScore c t < hiddenScore t) ∧
      (∀ c ∈ earlyVisited t 0 (replicatedFamily shape), (R : ℝ) * trainedScore c t < hiddenScore t) := by
  exact CertifiedSelection.replicated_tree_failure

end CertifiedSelectionChallenge
