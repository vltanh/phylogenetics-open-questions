module

public import SixTaxonRoot.Formulas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SixTaxonRoot

noncomputable section

/-- A symmetric, explicit lower bound for both winning score gaps. -/
def margin (x y z w : ℝ) : ℝ := (1 / 3 : ℝ) * w * z * (1 - w ^ 2) * (x + y)

/-- The bracket in the exact gap has a positive, uniform lower bound. -/
theorem bracket_lower (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    15 * (w + 1) * (x + y) ≤
      15 * (w + 1) * (2 * x + y) -
        2 * x * y * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3) := by
  have h2 : w ^ 2 ≤ w := by nlinarith
  have h3 : w ^ 3 ≤ w := by
    have h := mul_le_mul_of_nonneg_left h2 hw
    nlinarith
  have h4 : w ^ 4 ≤ w := by
    have h := mul_le_mul_of_nonneg_left h3 hw
    nlinarith
  have hp : w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3 ≤ 6 * w + 3 := by linarith
  have hp0 : 0 ≤ 2 * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3) := by positivity
  have hyP := mul_le_mul_of_nonneg_left hy1 hp0
  have hc : 0 ≤ 15 * (w + 1) -
      2 * y * (w ^ 4 + w ^ 3 + w ^ 2 + 3 * w + 3) := by nlinarith
  have hm := mul_nonneg hx hc
  nlinarith

/-- Quantitative separation for the two wrong root placements. -/
theorem root_score_margin (x y z w : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    margin x y z w ≤
      scoreC (fun a => splitProbability a x y z w) -
        scoreA (fun a => splitProbability a x y z w) ∧
    margin x y z w ≤
      scoreC (fun a => splitProbability a x y z w) -
        scoreB (fun a => splitProbability a x y z w) := by
  rw [score_gap_left, score_gap_right]
  have hww : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hf : 0 ≤ w * z * (1 - w) / 45 := by positivity
  have ha := mul_le_mul_of_nonneg_left (bracket_lower x y w hx hy hy1 hw hw1) hf
  have hb := mul_le_mul_of_nonneg_left (bracket_lower y x w hy hx hx1 hw hw1) hf
  constructor
  · calc
      margin x y z w = (w * z * (1 - w) / 45) * (15 * (w + 1) * (x + y)) := by
        unfold margin
        ring
      _ ≤ _ := ha
  · calc
      margin x y z w = (w * z * (1 - w) / 45) * (15 * (w + 1) * (y + x)) := by
        unfold margin
        ring
      _ ≤ _ := hb

/-- All positive finite branch lengths, including zero cherry-stem lengths,
are permitted. The root-adjacent cherry has the unique maximum score. -/
theorem root_score_unique (x y z w : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1) :
    scoreA (fun a => splitProbability a x y z w) <
      scoreC (fun a => splitProbability a x y z w) ∧
    scoreB (fun a => splitProbability a x y z w) <
      scoreC (fun a => splitProbability a x y z w) := by
  have hww : 0 < 1 - w ^ 2 := by nlinarith [sq_nonneg w]
  have hm : 0 < margin x y z w := by unfold margin; positivity
  obtain ⟨ha, hb⟩ := root_score_margin x y z w hx.le hx1 hy.le hy1 hz.le hw.le hw1.le
  constructor <;> linarith

/-- At the unresolved central root the three scores tie exactly. -/
theorem central_root_tie (x y z : ℝ) :
    scoreA (fun a => splitProbability a x y z 1) =
      scoreC (fun a => splitProbability a x y z 1) ∧
    scoreB (fun a => splitProbability a x y z 1) =
      scoreC (fun a => splitProbability a x y z 1) := by
  have h1 := score_gap_left x y z 1
  have h2 := score_gap_right x y z 1
  norm_num at h1 h2
  constructor <;> linarith

/-- Quantitative score separation for each of the three labelled root placements. -/
theorem rooted_data_margin (root i : Fin 3) (x y z w : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hne : i ≠ root) :
    margin x y z w ≤ dataScore (rootedData root x y z w) root -
      dataScore (rootedData root x y z w) i := by
  obtain ⟨ha, hb⟩ := root_score_margin x y z w hx hx1 hy hy1 hz hw hw1
  fin_cases root <;> fin_cases i <;>
    simp_all [rootedData, rootPermutation, canonicalData, dataScore, scoreA, scoreB, scoreC]

/-- The classifier is valid simultaneously for all three candidate roots. -/
theorem rooted_data_unique (root i : Fin 3) (x y z w : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1) (hne : i ≠ root) :
    dataScore (rootedData root x y z w) i <
      dataScore (rootedData root x y z w) root := by
  have h := rooted_data_margin root i x y z w hx.le hx1 hy.le hy1 hz.le hw.le hw1.le hne
  have hww : 0 < 1 - w ^ 2 := by nlinarith [sq_nonneg w]
  have hm : 0 < margin x y z w := by unfold margin; positivity
  linarith

/-- Equal nine-coordinate observations from two finite binary models force the
same root placement. All eight numerical branch parameters may differ. -/
theorem root_identifiable (root root' : Fin 3) (x y z w x' y' z' w' : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hz : 0 < z) (hw : 0 < w) (hw1 : w < 1)
    (hx' : 0 < x') (hx1' : x' ≤ 1) (hy' : 0 < y') (hy1' : y' ≤ 1)
    (hz' : 0 < z') (hw' : 0 < w') (hw1' : w' < 1)
    (heq : rootedData root x y z w = rootedData root' x' y' z' w') :
    root = root' := by
  by_contra hne
  have h1 := rooted_data_unique root root' x y z w hx hx1 hy hy1 hz hw hw1 (Ne.symm hne)
  have h2 := rooted_data_unique root' root x' y' z' w' hx' hx1' hy' hy1' hz' hw' hw1' hne
  rw [heq] at h1
  exact lt_asymm h1 h2

/-- Score errors are at most five times the coordinate error. -/
theorem dataScore_lipschitz (p q : SplitData) (ε : ℝ)
    (h : CoordinateError p q ε) (i : Fin 3) :
    |dataScore p i - dataScore q i| ≤ 5 * ε := by
  obtain ⟨hc, ht, ha⟩ := h i
  obtain ⟨hc0, hc1⟩ := abs_le.mp hc
  obtain ⟨ht0, ht1⟩ := abs_le.mp ht
  obtain ⟨ha0, ha1⟩ := abs_le.mp ha
  apply abs_le.mpr
  constructor <;> dsimp [dataScore] <;> linarith

/-- A deterministic error certificate for empirical root inference. -/
theorem root_score_robust (root : Fin 3) (x y z w ε : ℝ) (q : SplitData)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hclose : CoordinateError (rootedData root x y z w) q ε)
    (hgap : 10 * ε < margin x y z w) :
    ∀ i : Fin 3, i ≠ root → dataScore q i < dataScore q root := by
  intro i hne
  have hm := rooted_data_margin root i x y z w hx hx1 hy hy1 hz hw hw1 hne
  obtain ⟨hi0, hi1⟩ := abs_le.mp (dataScore_lipschitz _ _ ε hclose i)
  obtain ⟨hr0, hr1⟩ := abs_le.mp (dataScore_lipschitz _ _ ε hclose root)
  linarith

/-- The common margin is attained at a zero survival boundary; no larger
coefficient can hold uniformly up to that boundary. -/
theorem margin_sharp_at_boundary (y z w : ℝ) :
    scoreC (fun a => splitProbability a 0 y z w) -
      scoreA (fun a => splitProbability a 0 y z w) = margin 0 y z w := by
  rw [score_gap_left]
  unfold margin
  ring

/-- An observed score gap above ten coordinate-error units certifies its winner. -/
theorem empirical_winner_certified (p q : SplitData) (ε : ℝ) (winner : Fin 3)
    (hclose : CoordinateError p q ε)
    (hgap : ∀ i : Fin 3, i ≠ winner → 10 * ε < dataScore q winner - dataScore q i) :
    ∀ i : Fin 3, i ≠ winner → dataScore p i < dataScore p winner := by
  intro i hne
  have hg := hgap i hne
  obtain ⟨hi0, hi1⟩ := abs_le.mp (dataScore_lipschitz p q ε hclose i)
  obtain ⟨hr0, hr1⟩ := abs_le.mp (dataScore_lipschitz p q ε hclose winner)
  linarith

end
end SixTaxonRoot
