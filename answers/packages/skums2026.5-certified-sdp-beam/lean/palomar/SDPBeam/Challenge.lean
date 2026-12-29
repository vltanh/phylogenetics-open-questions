module

public import Mathlib

@[expose] public noncomputable section

namespace SDPBeam

open scoped BigOperators

def rowFloor {n : ℕ} (d : Fin (n + 3) → ℝ) : ℝ :=
  d 0 / 2 + (d 1 + d 2) / 4

def originalCherryCost {ι : Type*} [Fintype ι] (other cherry : ℝ)
    (left right weight : ι → ℝ) : ℝ :=
  other + cherry / 2 + ∑ k, (left k * (weight k / 2) + right k * (weight k / 2))

def quotientCherryCost {ι : Type*} [Fintype ι] (other cherry : ℝ)
    (left right weight : ι → ℝ) : ℝ :=
  other + cherry / 2 + ∑ k, ((left k + right k) / 2) * weight k

def certifiedLower (rootFloor upper discarded live : ℝ) : ℝ :=
  max rootFloor (min upper (min discarded live))

end SDPBeam

open SDPBeam

namespace SDPBeamChallenge

/-- Lemma 1 after the path-count identities identify the surviving indices and weights. -/
theorem cherry_contraction_cost {ι : Type*} [Fintype ι]
    (other cherry : ℝ) (left right weight : ι → ℝ) :
    originalCherryCost other cherry left right weight =
      quotientCherryCost other cherry left right weight := by
  sorry

/-- The sorted row bound in Proposition 2. The hypotheses are the Kraft sum
and the one-cherry cap on the first and first two partial sums. -/
theorem sorted_row_floor {n : ℕ} (d w : Fin (n + 3) → ℝ)
    (hsorted : Monotone d) (hnonneg : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hfirst : w 0 ≤ 1 / 2)
    (hsecond : w 0 + w 1 ≤ 3 / 4) :
    rowFloor d ≤ ∑ i, w i * d i := by
  sorry

/-- Proposition 3's row-sum consequence for four distinct endpoints of
two actual cherries. Each nonnegative penalty upgrades a distinct row. -/
theorem disjoint_cherries_strengthen_floor {ι : Type*} [Fintype ι]
    (base actual penalty : ι → ℝ) (endpoints : Fin 4 → ι)
    (hdistinct : Function.Injective endpoints)
    (hbase : ∀ i, base i ≤ actual i)
    (hcherry : ∀ e, base (endpoints e) + penalty (endpoints e) ≤ actual (endpoints e)) :
    ((∑ i, base i) + ∑ e, penalty (endpoints e)) / 2 ≤ (∑ i, actual i) / 2 := by
  sorry

/-- Theorem 4 given the branch-coverage certificate. A closed branch is
covered by the incumbent, the discarded minimum or the live minimum.
In the executable version an empty branch family is omitted from the minimum. -/
theorem certified_frontier_interval {T : Type*} (score : T → ℝ) (incumbent : T)
    (rootFloor discarded live : ℝ)
    (hroot : ∀ tree, rootFloor ≤ score tree)
    (hcover : ∀ tree, score incumbent ≤ score tree ∨
      discarded ≤ score tree ∨ live ≤ score tree) :
    (∀ tree, certifiedLower rootFloor (score incumbent) discarded live ≤ score tree) ∧
      (∃ tree, score tree = score incumbent) := by
  sorry

end SDPBeamChallenge
