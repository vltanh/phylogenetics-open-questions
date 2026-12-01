module
public import TransferRatio.Defs
@[expose] public section
namespace TransferRatio

/-- Bordewich and Semple, Theorem 2.1. -/
theorem marked_distance (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum (t.mark n) (u.mark n) := by
  sorry

/-- Theorem 1. The hypothesis is supplied by Olver et al., Theorems 8 and 17. -/
theorem approximation (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : TwoApproxOutput (t.mark n) (u.mark n) p) :
    distance n t u ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  rw [marked_distance n t u ht hu]
  exact ⟨Nat.sInf_le ⟨p, h.1, rfl⟩, h.2⟩

/-- Proposition 2. Exactly the blocks visible in both trees can receive the root label. -/
theorem attach_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (hp : IsAF t u p) (b : Block) (hb : b ∈ p) :
    IsAF (t.mark n) (u.mark n) (attach p b n) ↔ Visible t p b ∧ Visible u p b := by
  sorry

/-- Corollary 3, additive bound. -/
theorem marker_cost (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    optimum t u ≤ distance n t u ∧ distance n t u ≤ optimum t u + 1 := by
  sorry

/-- Corollary 3, equality test over optimal unmarked forests. -/
theorem zero_gap_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum t u ↔
      ∃ p : Forest, IsAF t u p ∧ p.card - 1 = optimum t u ∧
        ∃ b ∈ p, Visible t p b ∧ Visible u p b := by
  sorry

end TransferRatio

namespace TransferRatio

/-- Theorem 1, algorithmic statement. Input is a pair of ordinary trees. A uniform
word-RAM program returns the block indices for the leaf labels 0,...,n, with n the marker. -/
theorem quadratic_approximation :
    ∃ (program : List Inst) (wordFactor timeFactor : ℕ), 0 < wordFactor ∧
      ∀ (n : ℕ) (t u : Tree), t.onTaxa n → u.onTaxa n →
        let s := run program n wordFactor (timeFactor * (n + 1)^2) (treeInput n t u)
        let p := colors (n + 1) s.mem
        program.length ≤ s.pc ∧ IsAF (t.mark n) (u.mark n) p ∧
          distance n t u ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  sorry

/-- Proposition 2, linear listing. Input colors are bounded by the number of leaves.
The output is a 0/nonzero flag for the block of each taxon. -/
theorem linear_receivers :
    ∃ (program : List Inst) (wordFactor timeFactor : ℕ), 0 < wordFactor ∧
      ∀ (n : ℕ) (t u : Tree) (f : ℕ → ℕ), t.onTaxa n → u.onTaxa n →
        (∀ i < n, f i < n) → IsAF t u (colors n f) →
        let input := treeInput n t u ++ (List.range n).map f
        let s := run program n wordFactor (timeFactor * (n + 1)) input
        program.length ≤ s.pc ∧ ∀ i < n,
          let b := (Finset.range n).filter fun j => f j = f i
          (s.mem i ≠ 0 ↔ IsAF (t.mark n) (u.mark n) (attach (colors n f) b n)) := by
  sorry

end TransferRatio
