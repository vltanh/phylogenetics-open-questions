import RandomRates.Concentration

/-!
Literal neighbor-joining formulas under pendant shifts. These identities
justify applying the classical all-edge safety radius after lengthening
the pendant edges of both the true and observed dissimilarities equally.
The neighbor-joining safety-radius theorem itself remains cited background.
-/

noncomputable section

namespace RandomRates

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def shiftedDistance (d : ι → ι → ℝ) (s : ι → ℝ) (i j : ι) : ℝ :=
  d i j + s i + s j - if i = j then 2 * s i else 0

def njRow (d : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, d i j

def njQ (d : ι → ι → ℝ) (i j : ι) : ℝ :=
  ((Fintype.card ι : ℝ) - 2) * d i j - njRow d i - njRow d j

def njReduced (d : ι → ι → ℝ) (i j k : ι) : ℝ :=
  (d i k + d j k - d i j) / 2

theorem shiftedDistance_of_ne (d : ι → ι → ℝ) (s : ι → ℝ)
    {i j : ι} (hij : i ≠ j) :
    shiftedDistance d s i j = d i j + s i + s j := by
  simp [shiftedDistance, hij]

theorem shiftedDistance_diag (d : ι → ι → ℝ) (s : ι → ℝ) (i : ι) :
    shiftedDistance d s i i = d i i := by
  simp [shiftedDistance]
  <;> ring

theorem nj_row_shift (d : ι → ι → ℝ) (s : ι → ℝ) (i : ι) :
    njRow (shiftedDistance d s) i =
      njRow d i + ((Fintype.card ι : ℝ) - 2) * s i + ∑ j, s j := by
  classical
  simp [njRow, shiftedDistance, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, nsmul_eq_mul]
  <;> ring

theorem nj_q_shift (d : ι → ι → ℝ) (s : ι → ℝ)
    {i j : ι} (hij : i ≠ j) :
    njQ (shiftedDistance d s) i j = njQ d i j - 2 * ∑ k, s k := by
  unfold njQ
  rw [nj_row_shift, nj_row_shift, shiftedDistance_of_ne d s hij]
  ring

theorem nj_reduction_shift (d : ι → ι → ℝ) (s : ι → ℝ)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    njReduced (shiftedDistance d s) i j k = njReduced d i j k + s k := by
  unfold njReduced
  rw [shiftedDistance_of_ne d s hik, shiftedDistance_of_ne d s hjk,
    shiftedDistance_of_ne d s hij]
  ring

theorem pendant_shift_preserves_error (d observed : ι → ι → ℝ)
    (s : ι → ℝ) (i j : ι) :
    |shiftedDistance observed s i j - shiftedDistance d s i j| =
      |observed i j - d i j| := by
  congr 1
  unfold shiftedDistance
  ring

end RandomRates

end
