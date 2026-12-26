module
public import CertifiedSelection.Main

public section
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
    ∀ (candidates selected : Finset ℕ) (s : ℕ → ℝ) (k : ℕ)
      (upper : ℕ → ℝ) (least : ℕ → ℕ),
      selected ⊆ candidates → selected.card = k →
      (∀ j ∈ candidates, j ∉ selected → s j ≤ upper j ∧ least j ≤ j) →
      (∀ i ∈ selected, ∀ j ∈ candidates, j ∉ selected →
        BeforeBound (s i) (upper j) i (least j)) → TopK candidates selected s k := by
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
    ∀ (k R t : ℕ) (visible : ℝ), 0 < R → 4 * (k : ℝ) * R < (16 / 9 : ℝ) ^ t →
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
    ∀ (shape : CopyShape) (R t : ℕ), 0 < R →
      4 * (copies shape : ℝ) * R < (16 / 9 : ℝ) ^ t →
      (leafModels (copiedBlock ⟨20, 15, 15⟩ shape)).length = copies shape ∧
      (∀ c ∈ leafModels (copiedBlock ⟨20, 15, 15⟩ shape), trainedScore c t = hiddenScore t) ∧
      (∀ c ∈ greedyVisited t (replicatedFamily shape), (R : ℝ) * trainedScore c t < hiddenScore t) ∧
      (∀ c ∈ earlyVisited t 0 (replicatedFamily shape), (R : ℝ) * trainedScore c t < hiddenScore t) := by
  exact CertifiedSelection.replicated_tree_failure

theorem search_invariant :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ) (root : IndexTree)
      (q : List IndexTree) (S : Finset ℕ) (n b : ℕ),
      (∀ i e, 0 ≤ f i e) → Search paths f root q S n b →
      TopK (members root).toFinset S (fun i => pathMass paths (f i)) n ∧
      (∀ j, j ∈ members root ↔ j ∈ S ∨ Covered j q) ∧
      b + remainingForks q = (members root).length - 1 := by
  exact CertifiedSelection.search_invariant

theorem search_cost :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ) (root : IndexTree)
      (q : List IndexTree) (S : Finset ℕ) (n b : ℕ),
      (∀ i e, 0 ≤ f i e) → Search paths f root q S n b →
      1 + 2*b ≤ 2 * (members root).length - 1 := by
  exact CertifiedSelection.search_cost

theorem short_threshold :
    ∀ (k R t : ℕ), 2 * (Nat.log 2 (4*k*R) + 1) ≤ t →
      4 * (k : ℝ) * R < (16 / 9 : ℝ) ^ t := by
  exact CertifiedSelection.short_threshold

theorem overlap_formula :
    ∀ (query : Finset ℕ) (rows blocks : ℕ → Finset ℕ) (i : ℕ),
      overlap query rows blocks i =
        ((blocks i).sup (fun j => (query ∩ rows j).card) : ℕ) := by
  exact CertifiedSelection.overlap_formula

theorem shortlist_spec :
    ∀ (models : Finset ℕ) (s : ℕ → ℝ) (b : ℕ),
      TopK models (shortlist models s b) s (min b models.card) := by
  exact CertifiedSelection.shortlist_spec

theorem routing_work :
    ∀ (queries models : Finset ℕ) (s : ℕ → ℕ → ℝ) (b : ℕ),
      (∑ q ∈ queries, (shortlist models (s q) b).card) =
        queries.card * min b models.card := by
  exact CertifiedSelection.routing_work

theorem ancestor_selected :
    ∀ (models query : Finset ℕ) (rows blocks : ℕ → Finset ℕ) (b i j : ℕ),
      i ∈ models → i ≤ j → blocks j ⊆ blocks i →
      j ∈ shortlist models (overlap query rows blocks) b →
      i ∈ shortlist models (overlap query rows blocks) b := by
  exact CertifiedSelection.ancestor_selected

theorem retained_hits :
    ∀ (reports route full reduced : Finset ℕ) (mass : ℕ → ℝ) (k : ℕ),
      TopK reports full mass (min k reports.card) →
      TopK (reports ∩ route) reduced mass (min k (reports ∩ route).card) →
      full ∩ reduced = full ∩ route ∧ (reduced = full ↔ full ⊆ route) := by
  exact CertifiedSelection.retained_hits

theorem consensus_margin :
    ∀ {E : Type*} (full reduced : Finset ℕ) (mass : ℕ → ℝ) (count : ℕ → E → ℝ)
      (A B : Finset E) (C : ℝ),
      (∀ i, 0 ≤ mass i) →
      (∀ i, 0 ≤ ∑ e ∈ A, count i e) → (∀ i, ∑ e ∈ A, count i e ≤ C) →
      (∀ i, 0 ≤ ∑ e ∈ B, count i e) → (∀ i, ∑ e ∈ B, count i e ≤ C) →
      (omitted full reduced mass + omitted reduced full mass) * C <
        consensusObjective full mass count A - consensusObjective full mass count B →
      consensusObjective reduced mass count B < consensusObjective reduced mass count A := by
  exact CertifiedSelection.consensus_margin

theorem adaptive_work :
    ∀ (queries models : Finset ℕ) (query rows blocks : ℕ → Finset ℕ) (b minimum : ℕ),
      let weak := queries.filter fun q => (blocks 0).sup (votes (query q) rows) < minimum
      (∑ q ∈ queries, (adaptiveRoute models b minimum (query q) rows blocks).card) =
        weak.card * models.card + (queries.card - weak.card) * min b models.card := by
  exact CertifiedSelection.adaptive_work

theorem replacement_mass :
    ∀ (reports full reduced : Finset ℕ) (mass : ℕ → ℝ) (k : ℕ),
      (∀ i, 0 ≤ mass i) → TopK reports full mass k →
      reduced ⊆ reports → reduced.card ≤ k →
      omitted reduced full mass ≤ omitted full reduced mass := by
  exact CertifiedSelection.replacement_mass

theorem consensus_regret :
    ∀ {E : Type*} (reports full reduced : Finset ℕ) (mass : ℕ → ℝ) (count : ℕ → E → ℝ)
      (A B : Finset E) (C : ℝ) (k : ℕ),
      (∀ i, 0 ≤ mass i) → TopK reports full mass k →
      reduced ⊆ reports → reduced.card ≤ k → 0 ≤ C →
      (∀ i, 0 ≤ ∑ e ∈ A, count i e) → (∀ i, ∑ e ∈ A, count i e ≤ C) →
      (∀ i, 0 ≤ ∑ e ∈ B, count i e) → (∀ i, ∑ e ∈ B, count i e ≤ C) →
      consensusObjective reduced mass count A ≤ consensusObjective reduced mass count B →
      consensusObjective full mass count A - consensusObjective full mass count B ≤
        2 * omitted full reduced mass * C := by
  exact CertifiedSelection.consensus_regret

theorem root_selected :
    ∀ (models query : Finset ℕ) (rows blocks : ℕ → Finset ℕ) (b minimum : ℕ),
      0 ∈ models → 0 < b → (∀ i ∈ models, blocks i ⊆ blocks 0) →
      0 ∈ adaptiveRoute models b minimum query rows blocks := by
  exact CertifiedSelection.root_selected

theorem regret_attained :
    let mass : ℕ → ℝ := fun _ => 1
    let count : ℕ → Bool → ℝ := fun i e =>
      if (i = 0 ∨ i = 1) ∧ e = true ∨ i = 2 ∧ e = false then 1 else 0
    let full : Finset ℕ := {0,1}
    let reduced : Finset ℕ := {0,2}
    TopK {0,1,2} full mass 2 ∧ TopK {0,2} reduced mass 2 ∧
    (∀ i e, 0 ≤ count i e ∧ count i e ≤ 1) ∧
    consensusObjective reduced mass count {true} = consensusObjective reduced mass count {false} ∧
    omitted full reduced mass = 1 ∧
    consensusObjective full mass count {true} - consensusObjective full mass count {false} = 2 := by
  exact CertifiedSelection.regret_attained

end CertifiedSelectionChallenge
