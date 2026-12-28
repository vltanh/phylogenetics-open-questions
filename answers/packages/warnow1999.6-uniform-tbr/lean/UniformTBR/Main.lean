module

public import UniformTBR.Model

@[expose] public section

namespace UniformTBR

/-- Lemma 2, the conditional Fitch-set bounds (either root bit). -/
theorem fitchBounds {n : ℕ} (t : Tree (Fin n)) (s : Bool) (p : ℝ)
    (distinct : t.leaves.Nodup) (positive : 0 < p) (small : p ≤ 1 / 100) :
    mass (conditional p t s) (fun χ => (fitch (value χ) t).2 = .ambiguous) ≤ 3 * p ∧
    mass (conditional p t s) (fun χ => (fitch (value χ) t).2 = .singleton (!s)) ≤ 8 * p^2 ∧
    1 - 4 * p ≤
      mass (conditional p t s) (fun χ => (fitch (value χ) t).2 = .singleton s) := by
  sorry

/-- Section 2, the Fitch score realizes the minimum over internal root states. -/
theorem scoreCostBridge {n : ℕ} (l r : Tree (Fin n)) (χ : Fin n → Bool) :
    (score χ l r : WithTop ℕ) =
      min (rootCost χ (.fork l r) false) (rootCost χ (.fork l r) true) := by
  sorry

/-- Equation (1), free component scores cancel under a change of attachment. -/
theorem scoreDifference {n : ℕ} (l r : Side (Fin n)) (χ : Fin n → Bool) :
    (score χ l.rival r.rival : ℤ) - score χ l.original r.original =
      (if disjoint (fitch χ l.rival).2 (fitch χ r.rival).2 then 1 else 0) -
      (if disjoint (fitch χ l.original).2 (fitch χ r.original).2 then 1 else 0) := by
  sorry

/-- Equations (2) and (3), the one-site probabilities that the joining edge incurs a cost. -/
theorem attachmentBounds {n : ℕ} (l r : Side (Fin n)) (p : ℝ)
    (distinct : (l.original.leaves ++ r.original.leaves).Nodup)
    (moved : l.movedEndpoint = true ∨ r.movedEndpoint = true)
    (positive : 0 < p) (small : p ≤ 1 / 100) :
    mass (characterLaw p l.original r.original)
      (fun χ => disjoint (fitch (value χ) l.original).2 (fitch (value χ) r.original).2 = true)
      ≤ 29 * p / 25 ∧
    8 * p / 5 ≤ mass (characterLaw p l.original r.original)
      (fun χ => disjoint (fitch (value χ) l.rival).2 (fitch (value χ) r.rival).2 = true) := by
  sorry

/-- Theorem 1, population margin for each distinct one-move rival. -/
theorem populationMargin {n : ℕ} (T U : Topology n) (p : ℝ)
    (taxa : 4 ≤ n) (positive : 0 < p) (small : p ≤ 1 / 100)
    (neighbor : TBRNeighbor T U) :
    2 * p / 5 ≤ mean (characterLaw p T.left T.right) (fun χ =>
      (score (value χ) U.left U.right : ℝ) - score (value χ) T.left T.right) := by
  sorry

/-- Theorem 1, probability of any one-move rival tying or beating the generating tree. -/
theorem simultaneousMargin {n : ℕ} (T : Topology n) (m : ℕ) (p : ℝ)
    (taxa : 4 ≤ n) (positive : 0 < p) (small : p ≤ 1 / 100) :
    mass (replicate (characterLaw p T.left T.right) m)
      (fun data => ∃ U : Topology n, TBRNeighbor T U ∧ total U data ≤ total T data)
      ≤ 16 * (n : ℝ)^3 * Real.exp (-(m : ℝ) * p / 100) := by
  sorry

end UniformTBR
