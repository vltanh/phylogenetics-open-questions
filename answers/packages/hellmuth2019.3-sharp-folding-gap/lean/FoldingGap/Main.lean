module

public import FoldingGap.Fold
public import FoldingGap.Input

@[expose] public section

namespace FoldingGap

/-- The upper factor applies to every terminal-reticulation output whenever
    the comparison network has a positive hybrid count. -/
theorem terminal_factor {V W S : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype S]
    (F : Graph V S) (N : Graph W S) (hf : Valid F) (ht : Terminal F)
    (hp : 1 ≤ hybridCount N) :
    hybridCount F ≤ Fintype.card S * hybridCount N ∧
      hybridCount F - hybridCount N ≤ Fintype.card S - 1 := by
  have hb := terminal_bound hf ht
  constructor
  · exact hb.trans (by simpa using Nat.mul_le_mul_left (Fintype.card S) hp)
  · omega

/-- All claims use the literal network families and literal binary gene trees.
    The lower bound quantifies over every finite valid multi-arc-free network. -/
theorem sharp_terminal_gap (k : ℕ) :
    Fintype.card (Species k) = k+3 ∧
    WellBehaved (copyTree k false) ∧ WellBehaved (copyTree k true) ∧
    (∀ s, (leaves (copyTree k false) ++ leaves (copyTree k true)).count s = 2) ∧
    Valid (folded k) ∧ Binary (folded k) ∧ Terminal (folded k) ∧
    PairReconciles (folded k) (copyTree k false) (copyTree k true) ∧
    hybridCount (folded k) = k+3 ∧
    Valid (witness k) ∧ Binary (witness k) ∧
    PairReconciles (witness k) (copyTree k false) (copyTree k true) ∧
    hybridCount (witness k) = 1 ∧
    (∀ {W : Type} [Fintype W] [DecidableEq W] (N : Graph W (Species k)),
      Valid N → PairReconciles N (copyTree k false) (copyTree k true) → 1 ≤ hybridCount N) ∧
    hybridCount (folded k) - hybridCount (witness k) = k+2 := by
  refine ⟨by simp [Species,Fintype.card_sum,Nat.add_comm],
    (input_well_behaved k).1,(input_well_behaved k).2,exactly_two_copies k,
    folded_valid k,folded_binary k,folded_terminal k,folded_reconciliation k,
    folded_hybrid_count k,witness_valid k,witness_binary k,witness_reconciliation k,
    witness_hybrid_count k,fun N hn hr => positive_lower_bound k hn hr,?_⟩
  rw [folded_hybrid_count,witness_hybrid_count]
  omega

end FoldingGap
