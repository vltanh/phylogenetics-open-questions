import LinearBME.Weights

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
  classical
  have oldSum : treeLength pairs oldExtended oldDistance =
      treeLength pairs length oldDistance -
        treeLength (pairs.filter fun q => crosses q = true) length oldDistance / 2 := by
    unfold treeLength
    rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [hOld q hq]
    cases crosses q
    · simp
    · simp [pairWeight_succ]
      ring
  have newSum : treeLength tips newPath newDistance = sideAverage tips depth newDistance / 2 := by
    unfold treeLength sideAverage
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hNew i hi, added_tip_weight]
    ring
  rw [oldSum, newSum]
  ring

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
  have oldRow (i : Tip) :
      (∑ j ∈ opposite, pairWeight (aDepth i + bDepth j + 2) * distance i j) =
        crossedRow opposite aDepth bDepth distance i / 2 := by
    unfold crossedRow
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [crossed_pair_weight]
    ring
  have newTip : treeLength descendants (fun i => aDepth i + 2) newDistance =
      (∑ i ∈ descendants, (sideMass (aDepth i) * newDistance i) / 2) := by
    unfold treeLength
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [added_tip_weight]
    ring
  rw [newTip]
  simp_rw [oldRow, ← Finset.sum_div, Finset.sum_sub_distrib]
  ring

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
  congr 2
  apply Finset.sum_congr rfl
  intro u hu
  linarith [hE u hu, hF u hu, hG u hu]

/-- Count old paths lengthened at each insertion, either by stage or by pair. -/
theorem path_growth_work {Pair : Type*} (pairs : Finset Pair) (n : ℕ)
    (birth : Pair → ℕ) (path : Pair → ℕ → ℤ) (crosses : ℕ → Pair → Bool)
    (hBirth : ∀ q ∈ pairs, 3 ≤ birth q ∧ birth q ≤ n)
    (hBefore : ∀ q ∈ pairs, ∀ t ≤ birth q, crosses t q = false)
    (hStep : ∀ q ∈ pairs, ∀ t, birth q < t → t ≤ n →
      path q t - path q (t - 1) = (if crosses t q then 1 else 0)) :
    (∑ t ∈ Finset.Ico 4 (n + 1), ∑ q ∈ pairs, if crosses t q then (1 : ℤ) else 0) =
      ∑ q ∈ pairs, (path q n - path q (birth q)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hb := hBirth q hq
  calc
    _ = ∑ t ∈ Finset.Ico (birth q + 1) (n + 1), if crosses t q then (1 : ℤ) else 0 := by
      symm
      apply Finset.sum_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
      intro t ht htn
      have ht' := Finset.mem_Ico.mp ht
      have hle : t ≤ birth q := by
        simp only [Finset.mem_Ico] at htn
        omega
      simp [hBefore q hq t hle]
    _ = ∑ t ∈ Finset.Ico (birth q + 1) (n + 1), (path q t - path q (t - 1)) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' := Finset.mem_Ico.mp ht
      exact (hStep q hq t (by omega) (by omega)).symm
    _ = ∑ t ∈ Finset.Ico (birth q) n, (path q (t + 1) - path q t) := by
      rw [← Finset.sum_Ico_add' (fun t => path q t - path q (t - 1)) (birth q) n 1]
      simp
    _ = _ := Finset.sum_Ico_sub _ hb.2

end LinearBMEChallenge
