module
public import TransferRatio.Results
@[expose] public section
namespace TransferRatioChallenge
open TransferRatio

theorem marked_distance (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum (t.mark n) (u.mark n) := by
  exact TransferRatio.marked_distance n t u ht hu

theorem approximation (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : TwoApproxOutput (t.mark n) (u.mark n) p) :
    distance n t u ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  exact TransferRatio.approximation n t u ht hu p h

theorem attach_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (hp : IsAF t u p) (b : Block) (hb : b ∈ p) :
    IsAF (t.mark n) (u.mark n) (attach p b n) ↔ Visible t p b ∧ Visible u p b := by
  exact TransferRatio.attach_iff n t u ht hu p hp b hb

theorem marker_cost (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    optimum t u ≤ distance n t u ∧ distance n t u ≤ optimum t u + 1 := by
  exact TransferRatio.marker_cost n t u ht hu

theorem zero_gap_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum t u ↔
      ∃ p : Forest, IsAF t u p ∧ p.card - 1 = optimum t u ∧
        ∃ b ∈ p, Visible t p b ∧ Visible u p b := by
  exact TransferRatio.zero_gap_iff n t u ht hu

theorem quadratic_approximation :
    ∃ (program : List Inst) (wordFactor timeFactor : ℕ), 0 < wordFactor ∧
      ∀ (n : ℕ) (t u : Tree), t.onTaxa n → u.onTaxa n →
        let s := run program n wordFactor (timeFactor * (n + 1)^2) (treeInput n t u)
        let p := colors (n + 1) s.mem
        program.length ≤ s.pc ∧ IsAF (t.mark n) (u.mark n) p ∧
          distance n t u ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  exact TransferRatio.quadratic_approximation

theorem linear_receivers :
    ∃ (program : List Inst) (wordFactor timeFactor : ℕ), 0 < wordFactor ∧
      ∀ (n : ℕ) (t u : Tree) (f : ℕ → ℕ), t.onTaxa n → u.onTaxa n →
        (∀ i < n, f i < n) → IsAF t u (colors n f) →
        let input := treeInput n t u ++ (List.range n).map f
        let s := run program n wordFactor (timeFactor * (n + 1)) input
        program.length ≤ s.pc ∧ ∀ i < n,
          let b := (Finset.range n).filter fun j => f j = f i
          (s.mem i ≠ 0 ↔ IsAF (t.mark n) (u.mark n) (attach (colors n f) b n)) := by
  exact TransferRatio.linear_receivers

end TransferRatioChallenge
