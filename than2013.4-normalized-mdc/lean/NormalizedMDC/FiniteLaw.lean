module
public import NormalizedMDC.Correction

@[expose] public section
/-! Categorical presentations of the finite Kingman kernels. -/
namespace NormalizedMDC
open Tree
set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-- Exact probabilities of the 15 canonical gene topologies for a caterpillar source. -/
def catProbability (X Y : ℝ) : Fin 15 → ℝ := ![
  X*Y^3/18,
  X*Y*(3-2*Y^2)/18,
  X*Y^3/18,
  Y*(6-3*X-X*Y^2)/18,
  X*Y*(3-Y^2)/18,
  X*Y*(3-Y^2)/18,
  X*(Y^3-6*Y+6)/18,
  (X*Y^3+6*X*Y-12*X-12*Y+18)/18,
  X*(Y^3-6*Y+6)/18,
  X*Y^3/18,
  Y*(6-3*X-2*X*Y^2)/18,
  X*Y^3/18,
  X*Y^3/18,
  X*Y*(3-2*Y^2)/18,
  X*Y^3/18]

/-- Exact probabilities of the 15 canonical gene topologies for a balanced source. -/
def balProbability (X Y : ℝ) : Fin 15 → ℝ := ![
  X*(1-Y)/3+X*Y/18,
  X*Y/18,
  X*Y/18,
  (1-X)*(1-Y)+(1-X)*Y/3+X*(1-Y)/3+X*Y/9,
  X*Y/9,
  X*Y/9,
  X*Y/18,
  (1-X)*Y/3+X*Y/18,
  X*Y/18,
  X*Y/18,
  (1-X)*Y/3+X*Y/18,
  X*Y/18,
  X*(1-Y)/3+X*Y/18,
  X*Y/18,
  X*Y/18]

theorem cat_probability_sum (X Y : ℝ) : (∑ g, catProbability X Y g) = 1 := by
  norm_num [catProbability, Fin.sum_univ_succ]
  ring

theorem bal_probability_sum (X Y : ℝ) : (∑ g, balProbability X Y g) = 1 := by
  norm_num [balProbability, Fin.sum_univ_succ]
  ring

theorem cat_probability_nonneg (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (g : Fin 15) : 0 ≤ catProbability X Y g := by
  have hYm : 0 ≤ 1-Y := sub_nonneg.mpr hY1
  have hXm : 0 ≤ 1-X := sub_nonneg.mpr hX1
  have hY2 : Y^2 ≤ 1 := by nlinarith [mul_nonneg hYm (by linarith : 0 ≤ 1+Y)]
  have hXY2 : X*Y^2 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hY2 hX0]
  have hY3 : Y^3 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hY2 hY0]
  have hY3n : 0 ≤ Y^3 := pow_nonneg hY0 _
  have hcore : 0 ≤ Y^3-6*Y+6 := by nlinarith
  have hother : 0 ≤ 12-6*Y-Y^3 := by linarith
  have htrue : 0 ≤ X*Y^3+6*X*Y-12*X-12*Y+18 := by
    nlinarith [mul_nonneg hXm hother]
  have h3 : 0 ≤ 3-2*Y^2 := by linarith
  have h4 : 0 ≤ 6-3*X-X*Y^2 := by linarith
  have h5 : 0 ≤ 3-Y^2 := by linarith
  have h10 : 0 ≤ 6-3*X-2*X*Y^2 := by linarith
  fin_cases g <;> norm_num [catProbability] <;> positivity

theorem bal_probability_nonneg (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (g : Fin 15) : 0 ≤ balProbability X Y g := by
  have hYm : 0 ≤ 1-Y := sub_nonneg.mpr hY1
  have hXm : 0 ≤ 1-X := sub_nonneg.mpr hX1
  fin_cases g <;> norm_num [balProbability] <;> positivity

/-- The categorical law agrees exactly with the rooted finite-event kernel on the loss. -/
theorem cat_probability_corrected_mean (X Y : ℝ) (s : Fin 15) :
    (∑ g, catProbability X Y g * correctedLoss (quartet g) s) = correctedScore X Y s := by
  fin_cases s <;>
    norm_num [catProbability, Fin.sum_univ_succ, correctedScore, correctedLoss,
      msc, finish3, finish4, geneWeight, balanced, quartet, dc, properClades,
      clades, cover, leaves] <;> ring

theorem bal_probability_corrected_mean (X Y : ℝ) (s : Fin 15) :
    (∑ g, balProbability X Y g * correctedLoss (quartet g) s) =
      correctedBalancedScore X Y s := by
  fin_cases s <;>
    norm_num [balProbability, Fin.sum_univ_succ, correctedBalancedScore, correctedLoss,
      mscBalanced, finish3, finish4, geneWeight, balanced, quartet, dc, properClades,
      clades, cover, leaves] <;> ring

end NormalizedMDC
