import TrivialAlignment.Main

open scoped BigOperators List Classical

namespace TrivialAlignmentChallenge

open TrivialAlignment

theorem iid_assignment_weights_sum {α κ : Type*} [Fintype α] [Fintype κ]
    (π : α → ℝ) (hsum : ∑ a, π a = 1) :
    (∑ state : κ → α, ∏ k, π (state k)) = 1 := by
  exact TrivialAlignment.iid_assignment_weights_sum π hsum

theorem partitionMass_factorization {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c = ∏ k, componentFactor π component c k := by
  exact TrivialAlignment.partitionMass_factorization π component c

theorem partitionMass_compatible_formula {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α)
    (state : κ → α) (hc : ColumnCompatible component c state) :
    partitionMass π component c =
      ∏ k ∈ observedComponents component c, π (state k) := by
  exact TrivialAlignment.partitionMass_compatible_formula π hsum component c state hc

theorem partitionMass_eq_zero_of_incompatible {n : ℕ} {α κ : Type*}
    [Fintype α] [Fintype κ]
    (π : α → ℝ) (component : Fin (n + 1) → κ) (c : Column n α)
    (h : ¬∃ state, ColumnCompatible component c state) :
    partitionMass π component c = 0 := by
  exact TrivialAlignment.partitionMass_eq_zero_of_incompatible π component c h

theorem partitionMass_le_columnBound {n : ℕ} {α κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c ≤ columnBound π c := by
  exact TrivialAlignment.partitionMass_le_columnBound π hπ hsum component c

theorem forestMixture_le_columnBound {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : H → ℝ) (hw : ∀ h, 0 ≤ weight h) (hweight : ∑ h, weight h = 1)
    (component : H → Fin (n + 1) → κ) (c : Column n α) :
    forestMixture π weight component c ≤ columnBound π c := by
  exact TrivialAlignment.forestMixture_le_columnBound π hπ hsum weight hw hweight component c

theorem partitionMass_eq_columnBound_iff {n : ℕ} {α κ : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (component : Fin (n + 1) → κ) (c : Column n α) :
    partitionMass π component c = columnBound π c ↔
      ∃ state, ColumnCompatible component c state ∧
        Set.InjOn state (observedComponents component c) := by
  exact TrivialAlignment.partitionMass_eq_columnBound_iff π hπ0 hπ1 hsum component c

theorem zeroMass_eq_partitionMass {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (c : Column n α) :
    zeroMass π c = partitionMass π (fun _ : Fin (n + 1) => ()) c := by
  exact TrivialAlignment.zeroMass_eq_partitionMass π c

theorem row_sublist_expand {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) (i : Fin (n + 1)) : row A i <+ expand A := by
  exact TrivialAlignment.row_sublist_expand A i

theorem expand_realizes_common {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) : Common input (expand A) := by
  exact TrivialAlignment.expand_realizes_common A input hA

theorem wordWeight_expand {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → ℝ) (A : Alignment n α) :
    wordWeight π (expand A) = (A.map (columnBound π)).prod := by
  exact TrivialAlignment.wordWeight_expand π A

theorem greedyAlignment_realizes {n : ℕ} {α : Type*} [DecidableEq α]
    (input : Fin (n + 1) → List α) (w : List α) :
    Common input w → Realizes (greedyAlignment input w) input := by
  exact TrivialAlignment.greedyAlignment_realizes input w

theorem greedyAlignment_weight {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (input : Fin (n + 1) → List α) (w : List α) :
    wordWeight π w ≤ zeroLikelihood π (greedyAlignment input w) := by
  exact TrivialAlignment.greedyAlignment_weight π hπ input w

theorem exists_nonempty_alignment_of_common {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hπsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α)
    (w : List α) (hw : Common input w) :
    ∃ A : Alignment n α, Realizes A input ∧ (∀ c ∈ A, ∃ i, c i ≠ none) ∧
      wordWeight π w ≤ zeroLikelihood π A := by
  exact TrivialAlignment.exists_nonempty_alignment_of_common π hπ hπsum input w hw

theorem row_removeGapColumns {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Alignment n α) (i : Fin (n + 1)) :
    row (removeGapColumns A) i = row A i := by
  exact TrivialAlignment.row_removeGapColumns A i

theorem zeroLikelihood_removeGapColumns {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∑ a, π a = 1)
    (A : Alignment n α) :
    zeroLikelihood π (removeGapColumns A) = zeroLikelihood π A := by
  exact TrivialAlignment.zeroLikelihood_removeGapColumns π hπ A

theorem removeGapColumns_nonempty {n : ℕ} {α : Type*} [DecidableEq α]
    (A : Alignment n α) : ∀ c ∈ removeGapColumns A, ∃ i, c i ≠ none := by
  exact TrivialAlignment.removeGapColumns_nonempty A

theorem expand_length_le {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Alignment n α) : (expand A).length ≤ ∑ i, (row A i).length := by
  exact TrivialAlignment.expand_length_le A

theorem bounded_common_dominator {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α)
    (w : List α) (hw : Common input w) :
    ∃ z : List α, Common input z ∧ z.length ≤ ∑ i, (input i).length ∧
      wordWeight π w ≤ wordWeight π z := by
  exact TrivialAlignment.bounded_common_dominator π hπ hsum input w hw

theorem exists_best_common {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α) :
    ∃ w : List α, BestCommon π input w ∧ w.length ≤ ∑ i, (input i).length := by
  exact TrivialAlignment.exists_best_common π hπ hsum input

theorem exists_optimal_zero_alignment {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a)
    (hsum : ∑ a, π a = 1) (input : Fin (n + 1) → List α) :
    ∃ A : Alignment n α, Realizes A input ∧
      ∀ B : Alignment n α, Realizes B input → zeroLikelihood π B ≤ zeroLikelihood π A := by
  exact TrivialAlignment.exists_optimal_zero_alignment π hπ hsum input

theorem zeroLikelihood_le_expand {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (A : Alignment n α) : zeroLikelihood π A ≤ wordWeight π (expand A) := by
  exact TrivialAlignment.zeroLikelihood_le_expand π hπ hsum A

theorem forestLikelihood_le_expand {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) :
    forestLikelihood π weight component A ≤ wordWeight π (expand A) := by
  exact TrivialAlignment.forestLikelihood_le_expand π hπ hsum weight hw hweight component A

theorem dominating_zero_alignment {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ c h, 0 ≤ weight c h)
    (hweight : ∀ c, ∑ h, weight c h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) :
    ∃ B : Alignment n α, Realizes B input ∧
      forestLikelihood π weight component A ≤ zeroLikelihood π B := by
  exact TrivialAlignment.dominating_zero_alignment π hπ hsum weight hw hweight component A input hA

theorem zero_feasibility_iff {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (input : Fin (n + 1) → List α) (threshold : ℝ) :
    (∃ A : Alignment n α, Realizes A input ∧ threshold ≤ zeroLikelihood π A) ↔
      ∃ w : List α, Common input w ∧ threshold ≤ wordWeight π w := by
  exact TrivialAlignment.zero_feasibility_iff π hπ hsum input threshold

theorem optimal_common_witness {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (input : Fin (n + 1) → List α) (w : List α) (hbest : BestCommon π input w) :
    ∃ A : Alignment n α, Realizes A input ∧ zeroLikelihood π A = wordWeight π w := by
  exact TrivialAlignment.optimal_common_witness π hπ hsum input w hbest

theorem optimal_common_upper {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ c h, 0 ≤ weight c h)
    (hweight : ∀ c, ∑ h, weight c h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A ≤ wordWeight π w := by
  exact TrivialAlignment.optimal_common_upper π hπ hsum weight hw hweight component A input hA w hbest

theorem uniform_wordWeight {α : Type*} (ρ : ℝ) (w : List α) :
    wordWeight (fun _ : α => ρ) w = ρ ^ w.length := by
  exact TrivialAlignment.uniform_wordWeight ρ w

theorem uniform_threshold {α : Type*} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (w : List α) (k : ℕ) :
    ρ ^ k ≤ wordWeight (fun _ : α => ρ) w ↔ w.length ≤ k := by
  exact TrivialAlignment.uniform_threshold hρ hρ1 w k

theorem uniform_feasibility_iff {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hsum : ∑ _a : α, ρ = 1)
    (input : Fin (n + 1) → List α) (k : ℕ) :
    (∃ A : Alignment n α, Realizes A input ∧ ρ ^ k ≤ zeroLikelihood (fun _ : α => ρ) A) ↔
      ∃ w : List α, Common input w ∧ w.length ≤ k := by
  exact TrivialAlignment.uniform_feasibility_iff hρ hρ1 hsum input k

theorem estimated_composition_feasibility {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α]
    (Allowed : (α → ℝ) → Prop)
    (hprob : ∀ π, Allowed π → (∀ a, 0 ≤ π a) ∧ (∑ a, π a = 1))
    (input : Fin (n + 1) → List α) (threshold : ℝ) :
    (∃ π, Allowed π ∧ ∃ A : Alignment n α,
      Realizes A input ∧ threshold ≤ zeroLikelihood π A) ↔
    (∃ π, Allowed π ∧ ∃ w : List α,
      Common input w ∧ threshold ≤ wordWeight π w) := by
  exact TrivialAlignment.estimated_composition_feasibility Allowed hprob input threshold

theorem list_product_eq_iff {ι : Type*} (items : List ι) (score bound : ι → ℝ)
    (hscore : ∀ i ∈ items, 0 ≤ score i)
    (hle : ∀ i ∈ items, score i ≤ bound i)
    (hbound : ∀ i ∈ items, 0 < bound i) :
    (items.map score).prod = (items.map bound).prod ↔
      ∀ i ∈ items, score i = bound i := by
  exact TrivialAlignment.list_product_eq_iff items score bound hscore hle hbound

theorem list_attainment_iff {ι : Type*} (items : List ι) (score bound : ι → ℝ)
    (target : ℝ) (hscore : ∀ i ∈ items, 0 ≤ score i)
    (hle : ∀ i ∈ items, score i ≤ bound i)
    (hbound : ∀ i ∈ items, 0 < bound i)
    (htarget : (items.map bound).prod ≤ target) :
    (items.map score).prod = target ↔
      (items.map bound).prod = target ∧ ∀ i ∈ items, score i = bound i := by
  exact TrivialAlignment.list_attainment_iff items score bound target hscore hle hbound htarget

theorem forestLikelihoodFrom_indexed {n : ℕ} {α κ H : Type*}
    [Fintype α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (weight : ℕ → H → ℝ)
    (component : ℕ → H → Fin (n + 1) → κ) (start : ℕ)
    (A : Alignment n α) :
    forestLikelihoodFrom π weight component start A =
      ((indexedColumns start A).map (fun jc =>
        forestMixture π (weight jc.1) (component jc.1) jc.2)).prod := by
  exact TrivialAlignment.forestLikelihoodFrom_indexed π weight component start A

theorem indexed_bound_product {n : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (π : α → ℝ) (start : ℕ)
    (A : Alignment n α) :
    ((indexedColumns start A).map (fun jc => columnBound π jc.2)).prod =
      wordWeight π (expand A) := by
  exact TrivialAlignment.indexed_bound_product π start A

theorem forest_optimal_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 < π a) (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A = wordWeight π w ↔
      wordWeight π (expand A) = wordWeight π w ∧
        ∀ jc ∈ indexedColumns 0 A,
          forestMixture π (weight jc.1) (component jc.1) jc.2 = columnBound π jc.2 := by
  exact TrivialAlignment.forest_optimal_iff π hπ hsum weight hw hweight component A input hA w hbest

theorem forestMixture_eq_columnBound_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (weight : H → ℝ) (hw : ∀ h, 0 ≤ weight h) (hweight : ∑ h, weight h = 1)
    (component : H → Fin (n + 1) → κ) (c : Column n α) :
    forestMixture π weight component c = columnBound π c ↔
      ∀ h, 0 < weight h → ∃ state, ColumnCompatible (component h) c state ∧
        Set.InjOn state (observedComponents (component h) c) := by
  exact TrivialAlignment.forestMixture_eq_columnBound_iff π hπ0 hπ1 hsum weight hw hweight component c

theorem forest_optimal_certificate {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ0 : ∀ a, 0 < π a) (hπ1 : ∀ a, π a < 1)
    (hsum : ∑ a, π a = 1)
    (weight : ℕ → H → ℝ) (hw : ∀ j h, 0 ≤ weight j h)
    (hweight : ∀ j, ∑ h, weight j h = 1)
    (component : ℕ → H → Fin (n + 1) → κ)
    (A : Alignment n α) (input : Fin (n + 1) → List α)
    (hA : Realizes A input) (w : List α) (hbest : BestCommon π input w) :
    forestLikelihood π weight component A = wordWeight π w ↔
      wordWeight π (expand A) = wordWeight π w ∧
        ∀ jc ∈ indexedColumns 0 A, ∀ h, 0 < weight jc.1 h →
          ∃ state, ColumnCompatible (component jc.1 h) jc.2 state ∧
            Set.InjOn state (observedComponents (component jc.1 h) jc.2) := by
  exact TrivialAlignment.forest_optimal_certificate π hπ0 hπ1 hsum weight hw hweight component A input hA w hbest

theorem shared_saturation_iff {n : ℕ} {α κ H : Type*}
    [Fintype α] [DecidableEq α] [Fintype κ] [Fintype H]
    (π : α → ℝ) (hπ : ∀ a, 0 ≤ π a) (hsum : ∑ a, π a = 1)
    (component : H → Fin (n + 1) → κ) (A : Alignment n α) :
    (∃ weight : H → ℝ, (∀ h, 0 ≤ weight h) ∧ (∑ h, weight h) = 1 ∧
      ∀ c ∈ A, forestMixture π weight component c = columnBound π c) ↔
    ∃ h : H, ∀ c ∈ A, partitionMass π (component h) c = columnBound π c := by
  exact TrivialAlignment.shared_saturation_iff π hπ hsum component A

theorem k80_counterexample :
    k80Transition (1 / 2) (1 / 8) = 5 / 16 ∧
    (1 / 4 : ℝ) * k80Transition (1 / 2) (1 / 8) = 5 / 64 ∧
    (1 / 4 : ℝ) ^ 2 < (1 / 4) * k80Transition (1 / 2) (1 / 8) := by
  exact TrivialAlignment.k80_counterexample

end TrivialAlignmentChallenge
