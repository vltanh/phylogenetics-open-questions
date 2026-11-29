module
public import NormalizedMDC.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
/-! A two-sided shape correction for the four-taxon MDC loss. -/
namespace NormalizedMDC
open NormalizedMDC.Tree
set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-- The correction uses weights 2 and 3 for caterpillar and balanced gene trees,
and 4 and 5 for caterpillar and balanced candidate species trees. -/
def correctedLoss (g : Tree) (s : Fin 15) : ℝ :=
  geneWeight 2 3 g * (if balanced (quartet s) then 5 else 4) * (dc g (quartet s) : ℝ)

def correctedScore (X Y : ℝ) (s : Fin 15) : ℝ := msc X Y (fun g => correctedLoss g s)

/-- Finite Kingman event law on the balanced species tree ((0,1),(2,3)). -/
def mscBalanced (X Y : ℝ) (f : Tree → ℝ) : ℝ :=
  let A := leaf 0; let B := leaf 1; let C := leaf 2; let D := leaf 3
  (1-X)*(1-Y) * f (node (node A B) (node C D)) +
  (1-X)*Y * finish3 (node A B) C D f +
  X*(1-Y) * finish3 (node C D) A B f +
  X*Y * finish4 A B C D f

def correctedBalancedScore (X Y : ℝ) (s : Fin 15) : ℝ :=
  mscBalanced X Y (fun g => correctedLoss g s)

/-- A strictly positive witness for each false candidate on a caterpillar species tree. -/
def correctedCatGap (X Y : ℝ) (s : Fin 15) : ℝ := ![
  (8/3)*(9-X*Y^3-X*Y-3*X-4*Y),
  (4/3)*(18-X*Y^3-4*X*Y-8*X-5*Y),
  (4/3)*(18-2*X*Y^3-5*X*Y-6*X-5*Y),
  (1-Y)*(X*(5*Y^2+5*Y+4)+30)/3,
  (120-10*X*Y^3-38*X*Y-52*X-20*Y)/6,
  (120-10*X*Y^3-38*X*Y-52*X-20*Y)/6,
  (4/3)*(1-X)*(Y+6),
  0,
  (4/3)*(1-X)*(Y+6),
  (4/3)*(12-2*X*Y^3-5*X*Y-5*Y),
  (4/3)*(1-Y)*(X*Y^2+X*Y+4*X+6),
  (4/3)*(12-2*X*Y^3-5*X*Y-5*Y),
  (8/3)*(9-X*Y^3-X*Y-3*X-4*Y),
  (4/3)*(18-X*Y^3-4*X*Y-8*X-5*Y),
  (4/3)*(18-2*X*Y^3-5*X*Y-6*X-5*Y)] s

theorem corrected_cat_gap_eq (X Y : ℝ) (s : Fin 15) :
    correctedScore X Y s - correctedScore X Y trueTree = correctedCatGap X Y s := by
  fin_cases s <;>
    norm_num [correctedScore, correctedLoss, msc, finish3, finish4, geneWeight,
      balanced, quartet, trueTree, dc, properClades, clades, cover, leaves, Finset.subset_iff, correctedCatGap] <;> ring

private theorem products_lt_one {X Y : ℝ} (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) : X*Y < 1 ∧ X*Y^3 < 1 := by
  constructor
  · nlinarith [mul_lt_mul_of_pos_left hY1 hX0]
  · have hY2 : Y^2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr hY1) (by linarith : 0 < 1+Y)]
    have hY3 : Y^3 < 1 := by
      nlinarith [mul_lt_mul_of_pos_left hY2 hY0]
    nlinarith [mul_lt_mul_of_pos_left hY3 hX0]

theorem corrected_cat_strict (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) (s : Fin 15) (hs : s ≠ trueTree) :
    correctedScore X Y trueTree < correctedScore X Y s := by
  have hg := corrected_cat_gap_eq X Y s
  obtain ⟨hXY, hXY3⟩ := products_lt_one hX0 hX1 hY0 hY1
  have hXY0 : 0 < X*Y := mul_pos hX0 hY0
  have hXY20 : 0 ≤ X*Y^2 := mul_nonneg hX0.le (sq_nonneg Y)
  have hXm : 0 < 1-X := sub_pos.mpr hX1
  have hYm : 0 < 1-Y := sub_pos.mpr hY1
  have hgap : 0 < correctedCatGap X Y s := by
    fin_cases s <;> norm_num [trueTree] at hs <;>
      norm_num [correctedCatGap] <;>
      first | positivity | linarith | nlinarith | (apply mul_pos <;> positivity)
  linarith

/-- Explicit gap table on the balanced species tree. -/
def correctedBalGap (X Y : ℝ) (s : Fin 15) : ℝ := ![
  (4/3)*(1-X)*(Y+9),
  (4/3)*(18-2*X*Y-11*X-5*Y),
  (4/3)*(18-2*X*Y-11*X-5*Y),
  0,
  (10/3)*(9-X*Y-4*X-4*Y),
  (10/3)*(9-X*Y-4*X-4*Y),
  (4/3)*(18-2*X*Y-5*X-11*Y),
  (4/3)*(X+9)*(1-Y),
  (4/3)*(18-2*X*Y-5*X-11*Y),
  (4/3)*(18-2*X*Y-5*X-11*Y),
  (4/3)*(X+9)*(1-Y),
  (4/3)*(18-2*X*Y-5*X-11*Y),
  (4/3)*(1-X)*(Y+9),
  (4/3)*(18-2*X*Y-11*X-5*Y),
  (4/3)*(18-2*X*Y-11*X-5*Y)] s

theorem mscBalanced_mass (X Y : ℝ) : mscBalanced X Y (fun _ => 1) = 1 := by
  norm_num [mscBalanced, finish3, finish4] <;> ring

theorem corrected_bal_gap_eq (X Y : ℝ) (s : Fin 15) :
    correctedBalancedScore X Y s - correctedBalancedScore X Y rivalTree =
      correctedBalGap X Y s := by
  fin_cases s <;>
    norm_num [correctedBalancedScore, correctedLoss, mscBalanced, finish3, finish4,
      geneWeight, balanced, quartet, rivalTree, dc, properClades, clades, cover,
      leaves, Finset.subset_iff, correctedBalGap] <;> ring

theorem corrected_bal_strict (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) (s : Fin 15) (hs : s ≠ rivalTree) :
    correctedBalancedScore X Y rivalTree < correctedBalancedScore X Y s := by
  have hg := corrected_bal_gap_eq X Y s
  obtain ⟨hXY, _⟩ := products_lt_one hX0 hX1 hY0 hY1
  have hXm : 0 < 1-X := sub_pos.mpr hX1
  have hYm : 0 < 1-Y := sub_pos.mpr hY1
  have hgap : 0 < correctedBalGap X Y s := by
    fin_cases s <;> norm_num [rivalTree] at hs <;>
      norm_num [correctedBalGap] <;>
      first | positivity | linarith | nlinarith
  linarith

/-- The repaired loss uniquely recovers the caterpillar topology at the population level. -/
theorem corrected_cat_minimizer_iff (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) (s : Fin 15) :
    (∀ t, correctedScore X Y s ≤ correctedScore X Y t) ↔ s = trueTree := by
  constructor
  · intro hs
    by_contra hn
    exact (not_le_of_gt (corrected_cat_strict X Y hX0 hX1 hY0 hY1 s hn)) (hs trueTree)
  · rintro rfl t
    by_cases ht : t = trueTree
    · rw [ht]
    · exact (corrected_cat_strict X Y hX0 hX1 hY0 hY1 t ht).le

/-- The repaired loss uniquely recovers the balanced topology at the population level. -/
theorem corrected_bal_minimizer_iff (X Y : ℝ) (hX0 : 0 < X) (hX1 : X < 1)
    (hY0 : 0 < Y) (hY1 : Y < 1) (s : Fin 15) :
    (∀ t, correctedBalancedScore X Y s ≤ correctedBalancedScore X Y t) ↔ s = rivalTree := by
  constructor
  · intro hs
    by_contra hn
    exact (not_le_of_gt (corrected_bal_strict X Y hX0 hX1 hY0 hY1 s hn)) (hs rivalTree)
  · rintro rfl t
    by_cases ht : t = rivalTree
    · rw [ht]
    · exact (corrected_bal_strict X Y hX0 hX1 hY0 hY1 t ht).le

/-- The sum of costs over the 15 equally weighted gene topologies. -/
def candidateMeanNumerator (s : Fin 15) : ℕ :=
  ∑ g : Fin 15, dc (quartet g) (quartet s)

theorem candidate_mean_numerator (s : Fin 15) :
    candidateMeanNumerator s = if balanced (quartet s) then 24 else 30 := by
  fin_cases s <;> decide

/-- Uniform mean deep-coalescence cost for a candidate species quartet. -/
def candidateMean (s : Fin 15) : ℝ := (candidateMeanNumerator s : ℝ) / 15

theorem candidate_mean_formula (s : Fin 15) :
    candidateMean s = if balanced (quartet s) then 8/5 else 2 := by
  unfold candidateMean
  rw [candidate_mean_numerator]
  cases h : balanced (quartet s) <;> norm_num [h]

end NormalizedMDC
