module

public import EssentialMedian.Gap

import Mathlib.Tactic.Linarith

@[expose] public section

/-! The constructed observations form an essential sample. -/
namespace EssentialMedian
variable {E I : Type*} [Fintype E] [Nonempty E] [Fintype I] [DecidableEq I]

lemma sample_distance (u : E → ℝ) (label : E → I) (hs : Function.Surjective label)
    {ε : ℝ} (hε : 0 ≤ ε) {i j : I} (hij : i ≠ j) :
    tropicalDist (blockSample u label ε i) (blockSample u label ε j) = 2 * ε := by
  obtain ⟨e, he⟩ := hs j
  obtain ⟨f, hf⟩ := hs i
  apply le_antisymm
  · have h := dist_le (blockSample u label ε i) (blockSample u label ε j) (-ε) ε
        (by intro q; by_cases hi : label q = i <;> by_cases hj : label q = j <;>
          simp [blockSample, hi, hj, hij, Ne.symm hij] <;> linarith)
        (by intro q; by_cases hi : label q = i <;> by_cases hj : label q = j <;>
          simp [blockSample, hi, hj, hij, Ne.symm hij] <;> linarith)
    linarith
  · have h := pair_le_dist (blockSample u label ε i) (blockSample u label ε j) e f
    simp only [blockSample, he, hf, if_neg hij, if_neg (Ne.symm hij), ite_true] at h
    linarith

/-- Every observation is strictly worse than the center for the remaining observations. -/
theorem partition_essential (u : E → ℝ) (label : E → I)
    (hs : Function.Surjective label) (hcard : 3 ≤ Fintype.card I)
    {ε : ℝ} (hε : 0 < ε) : Essential (blockSample u label ε) := by
  intro i
  refine ⟨u, ?_⟩
  have hstrict (j : I) (hj : j ∈ Finset.univ.erase i) :
      tropicalDist u (blockSample u label ε j) <
        tropicalDist (blockSample u label ε i) (blockSample u label ε j) := by
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [center_distance u label hs hcard hε.le j,
      sample_distance u label hs hε.le (Ne.symm hji)]
    linarith
  apply Finset.sum_lt_sum
  · intro j hj
    exact (hstrict j hj).le
  · obtain ⟨j, hji, _⟩ := exists_third hcard i i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    exact ⟨j, hj, hstrict j hj⟩

end EssentialMedian
