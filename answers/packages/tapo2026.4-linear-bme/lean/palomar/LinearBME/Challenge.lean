import LinearBME.Defs

open scoped BigOperators
open LinearBME

namespace LinearBMEChallenge

/-- The score change when crossing old paths lengthen and new paths enter the tree. -/
theorem insertion_gain {Pair Tip : Type*} (pairs : Finset Pair) (tips : Finset Tip)
    (crosses : Pair → Bool) (length oldExtended : Pair → ℕ)
    (depth newPath : Tip → ℕ) (oldDistance : Pair → ℝ) (newDistance : Tip → ℝ)
    (hOld : ∀ q ∈ pairs, oldExtended q = length q + (if crosses q then 1 else 0))
    (hNew : ∀ i ∈ tips, newPath i = depth i + 2) :
    treeLength pairs oldExtended oldDistance + treeLength tips newPath newDistance -
        treeLength pairs length oldDistance =
      (sideAverage tips depth newDistance -
        treeLength (pairs.filter fun q => crosses q = true) length oldDistance) / 2 := by
  sorry

/-- For descendants of a retained edge, half the crossed old load is replaced
by half the new tip's load. The untouched contribution is carried through. -/
theorem selected_old_load_update {Tip Opposite : Type*}
    (descendants : Finset Tip) (opposite : Finset Opposite)
    (aDepth : Tip → ℕ) (bDepth : Opposite → ℕ) (distance : Tip → Opposite → ℝ)
    (newDistance : Tip → ℝ) (unchanged : ℝ) :
    unchanged +
        (∑ i ∈ descendants, ∑ j ∈ opposite,
          pairWeight (aDepth i + bDepth j + 2) * distance i j) +
        treeLength descendants (fun i => aDepth i + 2) newDistance =
      unchanged + (∑ i ∈ descendants, crossedRow opposite aDepth bDepth distance i) +
        (∑ i ∈ descendants,
          (sideMass (aDepth i) * newDistance i -
            crossedRow opposite aDepth bDepth distance i) / 2) := by
  sorry

/-- Substitution of the three arms at each internal endpoint in the
balanced edge formula. There is one endpoint for a pendant edge and two
for an internal edge. -/
theorem branch_estimate_from_loads {Endpoint : Type*} (ends : Finset Endpoint)
    (eLoad : ℝ) (ef eg fg fLoad gLoad : Endpoint → ℝ)
    (hE : ∀ u ∈ ends, eLoad = (ef u + eg u) / 2)
    (hF : ∀ u ∈ ends, fLoad u = (ef u + fg u) / 2)
    (hG : ∀ u ∈ ends, gLoad u = (eg u + fg u) / 2) :
    eLoad - (∑ u ∈ ends, fg u) / 2 =
      eLoad - (∑ u ∈ ends, (fLoad u + gLoad u - eLoad)) / 2 := by
  sorry

/-- Count old paths lengthened at each insertion, either by stage or by pair. -/
theorem path_growth_work {Pair : Type*} (pairs : Finset Pair) (n : ℕ)
    (birth : Pair → ℕ) (path : Pair → ℕ → ℤ) (crosses : ℕ → Pair → Bool)
    (hBirth : ∀ q ∈ pairs, 3 ≤ birth q ∧ birth q ≤ n)
    (hBefore : ∀ q ∈ pairs, ∀ t ≤ birth q, crosses t q = false)
    (hStep : ∀ q ∈ pairs, ∀ t, birth q < t → t ≤ n →
      path q t - path q (t - 1) = (if crosses t q then 1 else 0)) :
    (∑ t ∈ Finset.Ico 4 (n + 1), ∑ q ∈ pairs, if crosses t q then (1 : ℤ) else 0) =
      ∑ q ∈ pairs, (path q n - path q (birth q)) := by
  sorry

end LinearBMEChallenge
