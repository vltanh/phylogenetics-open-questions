module
public import TransferRatio.Results
@[expose] public section
namespace TransferRatioChallenge
open TransferRatio

theorem marked_distance (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum (t.mark n) (u.mark n) := by
  exact TransferRatio.marked_distance n t u ht hu

theorem forest_path (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : IsAF (t.mark n) (u.mark n) p) :
    ∃ k, Steps n t u k ∧ k ≤ p.card - 1 := by
  exact TransferRatio.forest_path n t u ht hu p h

theorem approximation (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : TwoApproxOutput (t.mark n) (u.mark n) p) :
    distance n t u ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  exact TransferRatio.approximation n t u ht hu p h

theorem approximation_path (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (h : TwoApproxOutput (t.mark n) (u.mark n) p) :
    ∃ k, Steps n t u k ∧ distance n t u ≤ k ∧ k ≤ p.card - 1 ∧ p.card - 1 ≤ 2 * distance n t u := by
  exact TransferRatio.approximation_path n t u ht hu p h

theorem attach_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (hp : IsAF t u p) (b : Block) (hb : b ∈ p) :
    IsAF (t.mark n) (u.mark n) (attach p b n) ↔ Visible t p b ∧ Visible u p b := by
  exact TransferRatio.attach_iff n t u ht hu p hp b hb

theorem receivers (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n)
    (p : Forest) (hp : IsAF t u p) (f : ℕ → Block) (m : Indexes t p f) (b : Block) (hb : b ∈ p) :
    b ∈ (scan f t).visible ∩ (scan f u).visible ↔
      IsAF (t.mark n) (u.mark n) (attach p b n) := by
  exact TransferRatio.receivers n t u ht hu p hp f m b hb

theorem marker_cost (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    optimum t u ≤ distance n t u ∧ distance n t u ≤ optimum t u + 1 := by
  exact TransferRatio.marker_cost n t u ht hu

theorem zero_gap_iff (n : ℕ) (t u : Tree) (ht : t.onTaxa n) (hu : u.onTaxa n) :
    distance n t u = optimum t u ↔
      ∃ p : Forest, IsAF t u p ∧ p.card - 1 = optimum t u ∧
        ∃ b ∈ p, Visible t p b ∧ Visible u p b := by
  exact TransferRatio.zero_gap_iff n t u ht hu

theorem quadratic_transfer (program : List Inst) (w c : ℕ) (hw : 0 < w)
    (out : QuadraticOutput program w c) : MachineGoals.quadratic_approximation := by
  exact TransferRatio.quadratic_transfer program w c hw out

theorem linear_transfer (program : List Inst) (w c : ℕ) (hw : 0 < w)
    (out : ScanOutput program w c) : MachineGoals.linear_receivers := by
  exact TransferRatio.linear_transfer program w c hw out

end TransferRatioChallenge
