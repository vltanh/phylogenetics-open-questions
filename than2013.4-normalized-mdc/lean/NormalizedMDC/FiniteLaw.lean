module
public import NormalizedMDC.Correction
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
/-! Categorical presentations of the finite Kingman kernels. -/
namespace NormalizedMDC
open NormalizedMDC.Tree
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

/-- A rooted topology event is equality of its proper nontrivial clade sets;
left/right child order does not enter this event. -/
def topologyEvent (t : Tree) (g : Fin 15) : ℝ :=
  if (properClades t).toFinset = (properClades (quartet g)).toFinset then 1 else 0

/-- The canonical representatives distinguish all fifteen topology events. -/
theorem canonical_topology_event (g h : Fin 15) :
    topologyEvent (quartet g) h = if g = h then 1 else 0 := by
  fin_cases g <;> fin_cases h <;>
    simp +decide [topologyEvent, quartet, properClades, clades, leaves]

/-- Direct derivation of every caterpillar topology probability from the merging law. -/
theorem cat_probability_event (X Y : ℝ) (g : Fin 15) :
    msc X Y (fun t => topologyEvent t g) = catProbability X Y g := by
  fin_cases g <;>
    simp +decide [catProbability, topologyEvent, msc, finish3, finish4,
      quartet, properClades, clades, leaves] <;> ring

/-- Direct derivation of every balanced topology probability from the merging law. -/
theorem bal_probability_event (X Y : ℝ) (g : Fin 15) :
    mscBalanced X Y (fun t => topologyEvent t g) = balProbability X Y g := by
  fin_cases g <;>
    simp +decide [balProbability, topologyEvent, mscBalanced, finish3, finish4,
      quartet, properClades, clades, leaves] <;> ring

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
      clades, cover, leaves, Finset.subset_iff] <;> ring

theorem bal_probability_corrected_mean (X Y : ℝ) (s : Fin 15) :
    (∑ g, balProbability X Y g * correctedLoss (quartet g) s) =
      correctedBalancedScore X Y s := by
  fin_cases s <;>
    norm_num [balProbability, Fin.sum_univ_succ, correctedBalancedScore, correctedLoss,
      mscBalanced, finish3, finish4, geneWeight, balanced, quartet, dc, properClades,
      clades, cover, leaves, Finset.subset_iff] <;> ring

/-- The same categorical law computes every original gene-shape weighted score. -/
theorem cat_probability_weighted_mean (X Y a b : ℝ) (s : Fin 15) :
    (∑ g, catProbability X Y g *
      (geneWeight a b (quartet g) * (dc (quartet g) (quartet s) : ℝ))) =
      score X Y a b s := by
  fin_cases s <;>
    norm_num [catProbability, Fin.sum_univ_succ, score, msc, finish3, finish4,
      geneWeight, balanced, quartet, dc, properClades, clades, cover, leaves, Finset.subset_iff] <;> ring

end NormalizedMDC
