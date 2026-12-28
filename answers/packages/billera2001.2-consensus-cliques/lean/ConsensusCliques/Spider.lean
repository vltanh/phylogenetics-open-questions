import ConsensusCliques.Basic

open scoped BigOperators
namespace ConsensusCliques

variable {ι σ : Type*} [Fintype ι] [DecidableEq σ]

/-- The sample's candidate spider objective is a quadratic with signed margin. -/
theorem spider_expansion (d : ι → Datum σ) (s : σ) (r : ℝ) :
    spiderObjective d s r = originObjective d + totalWeight d * r^2 -
      2*r*margin d s := by
  classical
  unfold spiderObjective originObjective totalWeight margin rayMass totalMass
  simp only [mul_sub, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : (d i).ray = s
  · simp [spiderSq, h.symm]
    ring
  · simp [spiderSq, h, Ne.symm h]
    ring

/-- All rays meet at the origin with the same squared sample loss. -/
theorem spider_origin (d : ι → Datum σ) (s : σ) :
    spiderObjective d s 0 = originObjective d := by
  rw [spider_expansion]
  ring

/-- A nonpositive margin makes the origin the unique minimum of this ray. -/
theorem spider_nonpositive_min (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (hg : margin d s ≤ 0)
    (r : ℝ) (hr : 0 ≤ r) :
    spiderObjective d s 0 ≤ spiderObjective d s r := by
  rw [spider_origin, spider_expansion]
  nlinarith [mul_nonneg hw.le (sq_nonneg r), mul_nonneg hr (neg_nonneg.mpr hg)]

/-- Positive margin: completing the square gives the exact minimizing radius. -/
theorem spider_positive_gap (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (r : ℝ) :
    spiderObjective d s r -
        spiderObjective d s (margin d s / totalWeight d) =
      totalWeight d * (r-margin d s / totalWeight d)^2 := by
  rw [spider_expansion, spider_expansion]
  field_simp [ne_of_gt hw]
  ring

/-- A strictly positive margin produces a strictly positive branch length. -/
theorem winning_radius_pos (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (hg : 0 < margin d s) :
    0 < winningRadius d s := by
  unfold winningRadius
  rw [max_eq_right (le_of_lt (div_pos hg hw))]
  exact div_pos hg hw

/-- A positive winner has a strictly better objective than the unresolved star. -/
theorem positive_beats_origin (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (hg : 0 < margin d s) :
    spiderObjective d s (margin d s / totalWeight d) < originObjective d := by
  have h := spider_positive_gap d s hw 0
  rw [spider_origin] at h
  have hp : 0 < totalWeight d * (margin d s / totalWeight d)^2 :=
    mul_pos hw (sq_pos_of_pos (div_pos hg hw))
  linarith

/-- Exact uniqueness of the minimizing positive-ray coordinate. -/
theorem spider_positive_unique (d : ι → Datum σ) (s : σ)
    (hw : 0 < totalWeight d) (r : ℝ)
    (hmin : spiderObjective d s r ≤
       spiderObjective d s (margin d s / totalWeight d)) :
    r = margin d s / totalWeight d := by
  have h := spider_positive_gap d s hw r
  have hsq : (r-margin d s / totalWeight d)^2 = 0 := by
    have hh : totalWeight d * (r-margin d s / totalWeight d)^2 ≤ 0 := by
      linarith
    nlinarith [sq_nonneg (r-margin d s / totalWeight d)]
  nlinarith

end ConsensusCliques
