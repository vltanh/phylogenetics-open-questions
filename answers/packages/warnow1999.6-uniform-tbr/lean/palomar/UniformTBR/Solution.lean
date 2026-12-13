module

public import UniformTBR.Main

@[expose] public section

open UniformTBR

namespace UniformTBRChallenge

/-- Section 2, the Fitch score realizes the minimum over internal root states. -/
theorem scoreCostBridge {n : ℕ} (l r : UniformTBR.Tree (Fin n)) (χ : Fin n → Bool) :
    (score χ l r : WithTop ℕ) =
      min (rootCost χ (.fork l r) false) (rootCost χ (.fork l r) true) := by
  exact UniformTBR.scoreCostBridge l r χ

/-- Theorem 1, population margin for each distinct one-move rival. -/
theorem populationMargin {n : ℕ} (T U : Topology n) (p : ℝ)
    (taxa : 4 ≤ n) (positive : 0 < p) (small : p ≤ 1 / 100)
    (neighbor : TBRNeighbor T U) :
    2 * p / 5 ≤ mean (characterLaw p T.left T.right) (fun χ =>
      (score (value χ) U.left U.right : ℝ) - score (value χ) T.left T.right) := by
  exact UniformTBR.populationMargin T U p taxa positive small neighbor

/-- Theorem 1, probability of any one-move rival tying or beating the generating tree. -/
theorem simultaneousMargin {n : ℕ} (T : Topology n) (m : ℕ) (p : ℝ)
    (taxa : 4 ≤ n) (positive : 0 < p) (small : p ≤ 1 / 100) :
    mass (replicate (characterLaw p T.left T.right) m)
      (fun data => ∃ U : Topology n, TBRNeighbor T U ∧ total U data ≤ total T data)
      ≤ 16 * (n : ℝ)^3 * Real.exp (-(m : ℝ) * p / 100) := by
  exact UniformTBR.simultaneousMargin T m p taxa positive small

end UniformTBRChallenge
