module

public import NormalizedMDC.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace NormalizedMDC
open Tree
set_option maxRecDepth 4096
set_option maxHeartbeats 0

theorem msc_mass (X Y : ℝ) : msc X Y (fun _ => 1) = 1 := by
  norm_num [msc, finish3, finish4]
  ring

theorem diameter_formula (g : Fin 15) :
    diameter g = if balanced (quartet g) then 2 else 3 := by
  fin_cases g <;> decide

theorem score_difference (X Y a b : ℝ) :
    score X Y a b trueTree - score X Y a b rivalTree = phase X Y a b / 18 := by
  norm_num [score, msc, trueTree, rivalTree, quartet, geneWeight, balanced,
    finish3, finish4, dc, properClades, clades, cover, leaves, Finset.subset_iff, phase]
  ring

theorem normalized_difference (X Y : ℝ) :
    normalizedScore X Y trueTree - normalizedScore X Y rivalTree =
      normalizedPhase X Y / 108 := by
  rw [normalizedScore, normalizedScore, score_difference]
  unfold phase normalizedPhase
  ring

theorem universal_witness (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    score (9/10) (9/10) a b rivalTree < score (9/10) (9/10) a b trueTree := by
  have h := score_difference (9/10) (9/10) a b
  norm_num [phase] at h
  linarith

theorem preferred_gap (X Y a b : ℝ) (s : Fin 15) :
    score X Y a b s - score X Y a b (preferred s) = preferredGap X Y a b s := by
  fin_cases s <;>
    norm_num [score, msc, trueTree, rivalTree, quartet, preferred, preferredGap,
      geneWeight, balanced, finish3, finish4, dc, properClades, clades, cover, leaves, Finset.subset_iff] <;>
    ring

theorem preferredGap_pos (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b)
    (s : Fin 15) (hs : s ≠ trueTree) (hr : s ≠ rivalTree) :
    0 < preferredGap X Y a b s := by
  have hx : 0 < 1-X := by linarith
  have hy : 0 < 1-Y := by linarith
  have h3 : 0 < 3-Y := by linarith
  fin_cases s <;> norm_num [trueTree, rivalTree, preferredGap] at * <;> positivity

theorem only_two_minimizers (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b)
    (s : Fin 15) (hs : IsMinimizer X Y a b s) : s = trueTree ∨ s = rivalTree := by
  by_contra h
  have hs' : s ≠ trueTree := fun hh => h (Or.inl hh)
  have hr' : s ≠ rivalTree := fun hh => h (Or.inr hh)
  have hp := preferredGap_pos X Y a b hX hX1 hY hY1 ha hb s hs' hr'
  have he := preferred_gap X Y a b s
  have hh := hs (preferred s)
  linarith

theorem preferred_le (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b) (s : Fin 15) :
    score X Y a b (preferred s) ≤ score X Y a b s := by
  by_cases hs : s = trueTree
  · subst s
    simp [preferred, trueTree, quartet, balanced]
  by_cases hr : s = rivalTree
  · subst s
    simp [preferred, rivalTree, quartet, balanced]
  have hp := preferredGap_pos X Y a b hX hX1 hY hY1 ha hb s hs hr
  have he := preferred_gap X Y a b s
  linarith

theorem phase_boundary (X Y a b : ℝ) :
    score X Y a b trueTree ≤ score X Y a b rivalTree ↔ phase X Y a b ≤ 0 := by
  have h := score_difference X Y a b
  constructor <;> intro hh <;> linarith

theorem true_minimizer_iff (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b) :
    IsMinimizer X Y a b trueTree ↔ phase X Y a b ≤ 0 := by
  constructor
  · intro h
    exact (phase_boundary X Y a b).mp (h rivalTree)
  · intro h s
    have hh := preferred_le X Y a b hX hX1 hY hY1 ha hb s
    unfold preferred at hh
    split at hh
    · exact le_trans ((phase_boundary X Y a b).mpr h) hh
    · exact hh

theorem rival_minimizer_iff (X Y a b : ℝ) (hX : 0 < X) (hX1 : X < 1)
    (hY : 0 < Y) (hY1 : Y < 1) (ha : 0 < a) (hb : 0 < b) :
    IsMinimizer X Y a b rivalTree ↔ 0 ≤ phase X Y a b := by
  have he := score_difference X Y a b
  constructor
  · intro h
    have hh := h trueTree
    linarith
  · intro h s
    have hh := preferred_le X Y a b hX hX1 hY hY1 ha hb s
    unfold preferred at hh
    split at hh
    · exact hh
    · have hc : score X Y a b rivalTree ≤ score X Y a b trueTree := by linarith
      exact le_trans hc hh

theorem weighting_coefficient_pos (X Y : ℝ) (hX : 0 < X) (hX1 : X ≤ 1)
    (hY : 0 < Y) (hY1 : Y ≤ 1) : 0 < -X*Y^3 - 3*X*Y + 6*Y := by
  have hy2 : Y^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1-Y by linarith) (show 0 ≤ 1+Y by linarith)]
  have hxy2 : X*Y^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 1-X by linarith) (sq_nonneg Y)]
  have hp : 0 < Y*(6-X*(Y^2+3)) := mul_pos hY (by nlinarith)
  nlinarith

theorem normalization_expands (X Y : ℝ) (hX : 0 < X) (hX1 : X ≤ 1)
    (hY : 0 < Y) (hY1 : Y ≤ 1) (hs : 0 ≤ standardPhase X Y) :
    0 < normalizedPhase X Y := by
  have hp := weighting_coefficient_pos X Y hX hX1 hY hY1
  unfold standardPhase at hs
  unfold normalizedPhase
  linarith

theorem normalization_strictly_expands :
    standardPhase (4/5) (4/5) < 0 ∧ 0 < normalizedPhase (4/5) (4/5) := by
  norm_num [standardPhase, normalizedPhase]

theorem robust_exclusion (X Y a b rTrue rRival ε : ℝ)
    (hg : 2*ε < phase X Y a b / 18)
    (ht : |rTrue - score X Y a b trueTree| ≤ ε)
    (hr : |rRival - score X Y a b rivalTree| ≤ ε) : rRival < rTrue := by
  have he := score_difference X Y a b
  have ht' := (abs_le.mp ht).1
  have hr' := (abs_le.mp hr).2
  linarith

end NormalizedMDC
