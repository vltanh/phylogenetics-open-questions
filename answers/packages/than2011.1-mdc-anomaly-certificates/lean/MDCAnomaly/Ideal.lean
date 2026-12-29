module

public import MDCAnomaly.BlockMoves
public import MDCAnomaly.Main

@[expose] public section
namespace MDCAnomaly
open MDCAnomaly.Tree

private def checkTaxa : Tree → Bool
  | leaf _ => true
  | fork a b => checkTaxa a && checkTaxa b && decide (Disjoint (taxa a) (taxa b))

private theorem checked (g : Tree) : checkTaxa g = true ↔ valid g := by
  induction g with
  | leaf _ => simp [checkTaxa, valid]
  | fork a b ih jh => simp [checkTaxa, valid, ih, jh, and_assoc]

theorem witness_support (z : Tree × ℚ) (hz : z ∈ witnessDistribution) : good z.1 := by
  have h : witnessDistribution.all
      (fun a => checkTaxa a.1 && decide (taxa a.1 = taxa reference)) = true := by
    set_option maxHeartbeats 0 in
    set_option maxRecDepth 100000 in
      decide +kernel
  have he := List.all_eq_true.mp h z hz
  simp only [Bool.and_eq_true, decide_eq_true_eq, checked] at he
  exact he

theorem ideal_score (K t : Tree) (hk : block K) (ht : taxa t ⊆ taxa reference) :
    meanCost (ideal K) (substBlock K t) = meanCost witnessDistribution t := by
  rw [meanCost, meanCost, ideal, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_apply, substitution_cost _ _ _ hk (witness_support z hz) ht]

private theorem nni_taxa (u : Tree) (hu : u ∈ nniMoves reference) : taxa u ⊆ taxa reference :=
  (nni_crosses _ _ (by simp only [reference, valid, taxa]; decide +kernel) hu).1.subset

private theorem unit_increase (K u : Tree)
    (hh : ∀ g, good g →
      dcCost (substBlock K g) (fork core K) + 1 ≤ dcCost (substBlock K g) u) :
    meanCost (ideal K) (fork core K) + 1 ≤ meanCost (ideal K) u := by
  rw [meanCost, meanCost, ideal, List.map_map, List.map_map, ← witness_normalized,
    ← List.sum_map_add]
  apply List.sum_le_sum
  intro z hz
  simp only [Function.comp_apply]
  have h : (0 : ℚ) ≤ z.2 := of_decide_eq_true (List.all_eq_true.mp witness_nonnegative z hz)
  have e : (dcCost (substBlock K z.1) (fork core K) : ℚ) + 1 ≤
      dcCost (substBlock K z.1) u := by exact_mod_cast hh _ (witness_support z hz)
  simpa [mul_add] using mul_le_mul_of_nonneg_left e h

theorem ideal_margins (K : Tree) (hk : block K) :
    meanCost (ideal K) (fork core K) - meanCost (ideal K) (substBlock K rival) = gamma ∧
      ∀ u ∈ nniMoves (fork core K),
        eta ≤ meanCost (ideal K) u - meanCost (ideal K) (fork core K) := by
  have h := ideal_score K reference hk (Finset.Subset.refl _)
  change meanCost (ideal K) (fork core K) = _ at h
  constructor
  · have ht : taxa rival ⊆ taxa reference := by decide +kernel
    rw [h, ideal_score _ _ hk ht]
    exact nonlocal_improvement
  · intro u hu
    rcases expanded_move K u hk hu with ⟨t, ht, rfl⟩ | he
    · rw [h, ideal_score _ _ hk (nni_taxa t ht)]
      exact of_decide_eq_true (List.all_eq_true.mp quantitative_nni_margin _ ht)
    · have hi := unit_increase K u he
      have : eta ≤ 1 := by decide +kernel
      linarith

end MDCAnomaly
