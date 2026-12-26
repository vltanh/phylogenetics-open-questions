import WatermanCandidates.Counting

namespace WatermanCandidates

theorem example_gap_difference (a b : ℕ) :
    exampleGap b - exampleGap a = ((b : ℝ) - (a : ℝ)) *
      (1 + 1 / (((a : ℝ) + 1) * ((b : ℝ) + 1))) := by
  have ha : (a : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b : ℝ) + 1 ≠ 0 := by positivity
  unfold exampleGap
  field_simp [ha, hb]
  <;> ring

theorem example_gap_strict_mono : StrictMono exampleGap := by
  intro a b hab
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hfactor : (0 : ℝ) < 1 + 1 / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by positivity
  have h : 0 < exampleGap b - exampleGap a := by
    rw [example_gap_difference]
    exact mul_pos (sub_pos.mpr hab') hfactor
  linarith

theorem example_gap_subadditive_defect (a b : ℕ) :
    exampleGap a + exampleGap b - exampleGap (a + b) =
      (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ) + 2) /
        (((a : ℝ) + 1) * ((b : ℝ) + 1) * ((a : ℝ) + (b : ℝ) + 1)) := by
  have ha : (a : ℝ) + 1 ≠ 0 := by positivity
  have hb : (b : ℝ) + 1 ≠ 0 := by positivity
  have hab : (a : ℝ) + (b : ℝ) + 1 ≠ 0 := by positivity
  unfold exampleGap
  push_cast
  field_simp [ha, hb, hab]
  <;> ring

theorem example_gap_law : GapLaw exampleGap := by
  refine ⟨by norm_num [exampleGap], example_gap_strict_mono.monotone, ?_⟩
  intro a b
  have h : 0 ≤ exampleGap a + exampleGap b - exampleGap (a + b) := by
    rw [example_gap_subadditive_defect]
    positivity
  linarith

theorem example_gap_strict_subadditive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    exampleGap (a + b) < exampleGap a + exampleGap b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : 0 < exampleGap a + exampleGap b - exampleGap (a + b) := by
    rw [example_gap_subadditive_defect]
    positivity
  linarith

theorem example_gap_curvature (k : ℕ) :
    (exampleGap (k + 1) - exampleGap k) -
      (exampleGap (k + 2) - exampleGap (k + 1)) =
        2 / (((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have h11 : ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
  have h21 : ((k : ℝ) + 2) + 1 ≠ 0 := by positivity
  unfold exampleGap
  push_cast
  field_simp [h1, h2, h3, h11, h21]
  <;> ring

/-- Paper Theorem 6(a): the fixed witness has genuinely decreasing gap increments. -/
theorem example_gap_strict_concavity (k : ℕ) :
    exampleGap (k + 2) - exampleGap (k + 1) < exampleGap (k + 1) - exampleGap k := by
  have h : 0 < (exampleGap (k + 1) - exampleGap k) -
      (exampleGap (k + 2) - exampleGap (k + 1)) := by
    rw [example_gap_curvature]
    positivity
  linarith

theorem example_gap_unbounded_lower (k : ℕ) : (k : ℝ) ≤ exampleGap k := by
  unfold exampleGap
  have h : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
  linarith

/-- Paper Theorem 6(b): a fixed strictly concave cost gives maximal growth in every order. -/
theorem example_maximal_candidate_count (m : ℕ) :
    (candidateSet exampleGap m m).card = m := by
  rw [candidate_count (fun k hk => example_gap_strict_subadditive k 1 hk (by omega))]
  omega

theorem example_scan_formula (n : ℕ) :
    3 * rawScanCount exampleGap n + n = n ^ 3 + 3 * n ^ 2 := by
  exact raw_scan_formula (fun k hk => example_gap_strict_subadditive k 1 hk (by omega)) n

end WatermanCandidates
