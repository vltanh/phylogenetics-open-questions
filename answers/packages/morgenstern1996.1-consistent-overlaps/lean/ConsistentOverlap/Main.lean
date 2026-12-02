import ConsistentOverlap.Defs

open ConsistentOverlap
open scoped BigOperators

namespace ConsistentOverlapChallenge

theorem per_row_feasibility {ι : Type*} (W : ι → Witness) (H : Finset ι) :
    columnEmbedding W H ↔ ∀ row, ordered (unionMap W H row) := by
  sorry

theorem separate_row_optima {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (library H : Finset ι) (included : H ⊆ library)
    (choices : ∀ w, bestForRow W library (H.filter (fun i => (W i).row = w)) w) :
    columnEmbedding W H ∧
      ∀ E ⊆ library, columnEmbedding W E → reward W E ≤ reward W H := by
  sorry

theorem blocks_realize_weights {ι : Type*} (W : ι → Witness) (library : Finset ι)
    (valid : ∀ i ∈ library, (W i).valid) (row : ℕ) (chain : List Block)
    (orderedBlocks : chain.Pairwise Block.before)
    (members : ∀ B ∈ chain, candidate W library row B) :
    ∃ H ⊆ library, (∀ i ∈ H, (W i).row = row) ∧ columnEmbedding W H ∧
      reward W H = chainScore W library row chain := by
  sorry

theorem witnesses_compress_to_blocks {ι : Type*} (W : ι → Witness) (library H : Finset ι)
    (valid : ∀ i ∈ library, (W i).valid) (row : ℕ) (sub : H ⊆ library)
    (oneRow : ∀ i ∈ H, (W i).row = row) (feasible : columnEmbedding W H) :
    ∃ chain : List Block, chain.Pairwise Block.before ∧
      (∀ B ∈ chain, candidate W library row B) ∧ reward W H ≤ chainScore W library row chain := by
  sorry

theorem bipartite_conflict_cover {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (left right kept : Finset ι) (row : ℕ) (disjoint : Disjoint left right)
    (oneRow : ∀ i ∈ left ∪ right, (W i).row = row)
    (leftOK : columnEmbedding W left) (rightOK : columnEmbedding W right)
    (included : kept ⊆ left ∪ right) :
    columnEmbedding W kept ↔ cover W left right ((left ∪ right) \ kept) := by
  sorry

theorem minimum_cut_cost_is_cover_weight {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (left right sourceSide : Finset ι) (penalty : ℝ) (disjoint : Disjoint left right)
    (nonneg : ∀ i ∈ left ∪ right, 0 ≤ (W i).reward)
    (large : reward W (left ∪ right) < penalty)
    (minimum : ∀ S, cutCost W left right sourceSide penalty ≤ cutCost W left right S penalty) :
    let dropped := (left \ sourceSide) ∪ (right ∩ sourceSide)
    cover W left right dropped ∧ cutCost W left right sourceSide penalty = reward W dropped := by
  sorry

theorem sharp_half_bound {ι : Type*} [DecidableEq ι] (W : ι → Witness)
    (left right chosen : Finset ι) (disjoint : Disjoint left right)
    (valid : ∀ i ∈ left ∪ right, (W i).valid)
    (leftOK : columnEmbedding W left) (rightOK : columnEmbedding W right)
    (chosenSub : chosen ⊆ left ∪ right)
    (optimal : ∀ H ⊆ left ∪ right, columnEmbedding W H → reward W H ≤ reward W chosen) :
    reward W (left ∪ right) / 2 ≤ reward W chosen ∧ reward W chosen ≤ reward W (left ∪ right) := by
  sorry

theorem one_column_sharp_witness :
    reward sharpWitness Finset.univ = 2 ∧
    (∃ H : Finset (Fin 2), columnEmbedding sharpWitness H ∧ reward sharpWitness H = 1) ∧
    ∀ H : Finset (Fin 2), columnEmbedding sharpWitness H → reward sharpWitness H ≤ 1 := by
  sorry

theorem acyclic_quotient_gives_alignment {n : ℕ} (lengths : Fin n → ℕ)
    (E : Setoid (Position lengths)) :
    (∀ a : Quotient E, ¬ Relation.TransGen (succession lengths E) a a) ↔
    ∃ order : Quotient E → ℕ, Function.Injective order ∧
      ∀ a b, succession lengths E a b → order a < order b := by
  sorry

end ConsistentOverlapChallenge
