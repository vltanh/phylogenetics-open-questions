import FoldingGap.Main

namespace FoldingGapChallenge
open FoldingGap

theorem terminal_factor {V W S : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype S]
    (F : FoldingGap.Graph V S) (N : FoldingGap.Graph W S) (hf : Valid F) (ht : Terminal F)
    (hp : 1 ≤ hybridCount N) :
    hybridCount F ≤ Fintype.card S * hybridCount N ∧
      hybridCount F - hybridCount N ≤ Fintype.card S - 1 := by
  exact FoldingGap.terminal_factor F N hf ht hp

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
    (∀ {W : Type} [Fintype W] [DecidableEq W] (N : FoldingGap.Graph W (Species k)),
      Valid N → PairReconciles N (copyTree k false) (copyTree k true) → 1 ≤ hybridCount N) ∧
    hybridCount (folded k) - hybridCount (witness k) = k+2 := by
  exact FoldingGap.sharp_terminal_gap k

end FoldingGapChallenge
