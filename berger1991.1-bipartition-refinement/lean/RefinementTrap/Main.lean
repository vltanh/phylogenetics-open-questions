import RefinementTrap.Finite

namespace RefinementTrap

private theorem score_of_pattern {w : Weights} {a b : Alignment}
    (h : pattern a = pattern b) : score w a = score w b := by
  unfold score
  rw [h]

private theorem basin_score {w : Weights} {a : Alignment} (h : InBasin a) :
    score w a = score w start := by
  rcases h with rfl | rfl
  · rfl
  · exact score_of_pattern (show pattern reversed = pattern start by decide)

/-- Exact characterization; no optimum or local-search assumption appears on the right. -/
theorem strictTrap_iff_cone (w : Weights) : StrictTrap w ↔ Cone w := by
  constructor
  · intro h i
    obtain ⟨hp, hm, hn⟩ := competitors_reachable i
    rcases h start (competitor i) (Or.inl rfl) hp hm with hb | hs
    · exact False.elim (hn hb)
    · exact hs
  · intro hc a b ha hp hm
    rcases classify_successor a b ha hp hm with h | ⟨i, h⟩
    · exact Or.inl ((basin_pattern b hp).mp h)
    · exact Or.inr (by rw [score_of_pattern h, basin_score ha]; exact hc i)

/-- Even tied replacements remain in the basin; randomization and best-of-all-splits agree. -/
theorem nondecreasing_stays {w : Weights} (hc : Cone w) {a b : Alignment}
    (ha : InBasin a) (hp : Packed b) (hm : Move a b)
    (hs : score w a ≤ score w b) : InBasin b := by
  rcases (strictTrap_iff_cone w).mpr hc a b ha hp hm with h | h
  · exact h
  · exact False.elim ((not_lt_of_ge hs) h)

/-- Arbitrarily long, adaptively chosen traces cannot escape. -/
theorem every_trace_stays {w : Weights} (hc : Cone w) (trace : ℕ → Alignment)
    (h0 : InBasin (trace 0))
    (hp : ∀ t, Packed (trace (t + 1)))
    (hm : ∀ t, Move (trace t) (trace (t + 1)))
    (hs : ∀ t, score w (trace t) ≤ score w (trace (t + 1))) :
    ∀ t, InBasin (trace t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact nondecreasing_stays hc ih (hp t) (hm t) (hs t)

/-- A conventional positive gap penalty is allowed after shifting the six substitutions. -/
theorem conventional_score_identity (w : Weights) (g : ℝ) (a : Alignment) :
    spScore (shiftedScores w g) g a = score w a - 12 * g := by
  simp only [spScore, shiftedScores, score, evaluate]
  have ht : ∀ e : Fin 6,
      (if pattern a e then w e - 2 * g else -2 * g) =
      (if pattern a e then w e else 0) - 2 * g := by
    intro e
    split_ifs <;> ring
  simp_rw [ht]
  rw [Finset.sum_sub_distrib]
  simp <;> ring

/-- Substitution shifting preserves every score comparison, including tied moves. -/
theorem conventional_comparison (w : Weights) (g : ℝ) (a b : Alignment) :
    (spScore (shiftedScores w g) g a ≤ spScore (shiftedScores w g) g b) ↔
      score w a ≤ score w b := by
  rw [conventional_score_identity, conventional_score_identity]
  constructor <;> intro h <;> linarith

/-- The twelve non-basin scores in the symmetric family. -/
theorem family_competitor_scores (u v k : ℝ) :
    (fun i => score (paramWeights u v k) (competitor i)) =
      ![0, u, v, -k, -k, v, u, u + v - k, u + v - k,
        u + v - k, u + v - k, 2 * u + 2 * v - 2 * k] := by
  funext i
  fin_cases i <;>
    simp [score, evaluate, pattern, edges, competitor, paramWeights, Fin.sum_univ_succ] <;> ring

theorem family_named_scores (u v k : ℝ) :
    score (paramWeights u v k) start = 2 * u ∧
    score (paramWeights u v k) target = 2 * v ∧
    score (paramWeights u v k) crossed = -2 * k ∧
    score (paramWeights u v k) bridge = v := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [score, evaluate, pattern, edges, start, target, crossed, bridge,
      paramWeights, Fin.sum_univ_succ] <;> ring

/-- An open scoring family, with an optional stronger non-strict conflict bound. -/
theorem family_cone (u v k : ℝ) (hu : 0 < u) (huv : u < v)
    (hvu : v < 2 * u) (hk : u + v ≤ k) : Cone (paramWeights u v k) := by
  intro i
  have he := congrFun (family_competitor_scores u v k) i
  rw [he, (family_named_scores u v k).1]
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> linarith

/-- The global optimum is attained, and equals twice the alternative-pair reward. -/
theorem family_global_optimum (u v k : ℝ) (hu : 0 < u) (huv : u < v)
    (hvu : v < 2 * u) (hk : u + v ≤ k) :
    Packed target ∧ score (paramWeights u v k) target = 2 * v ∧
      ∀ a : Alignment, score (paramWeights u v k) a ≤ 2 * v := by
  have hn := family_named_scores u v k
  refine ⟨finite_witnesses.2.2.1, hn.2.1, ?_⟩
  intro a
  rcases classify_all a with h | h | h | ⟨i, h⟩
  · rw [score_of_pattern h, hn.1]; linarith
  · rw [score_of_pattern h, hn.2.1]
  · rw [score_of_pattern h, hn.2.2.1]; linarith
  · rw [score_of_pattern h]
    have hc := family_cone u v k hu huv hvu hk i
    rw [hn.1] at hc
    linarith

/-- Every first step out of the basin must lose at least `2u-v` reward. -/
theorem exit_barrier (u v k : ℝ) (hu : 0 < u) (huv : u < v)
    (hk : u + v ≤ k) {a b : Alignment}
    (ha : InBasin a) (hp : Packed b) (hm : Move a b) (hb : ¬ InBasin b) :
    score (paramWeights u v k) b ≤ v := by
  rcases classify_successor a b ha hp hm with h | ⟨i, h⟩
  · exact False.elim (hb ((basin_pattern b hp).mp h))
  · rw [score_of_pattern h]
    have he := congrFun (family_competitor_scores u v k) i
    rw [he]
    fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] <;> linarith

/-- The barrier is attained by the explicit path `ab|cd -> b|ac|d -> ac|bd`. -/
theorem barrier_attained (u v k : ℝ) :
    Packed bridge ∧ Move start bridge ∧ Move bridge target ∧ ¬ InBasin bridge ∧
      score (paramWeights u v k) bridge = v ∧
      score (paramWeights u v k) start - score (paramWeights u v k) bridge = 2 * u - v := by
  obtain ⟨_, _, _, hp, hm, hm', hb, _, _⟩ := finite_witnesses
  have hn := family_named_scores u v k
  exact ⟨hp, hm, hm', hb, hn.2.2.2, by rw [hn.1, hn.2.2.2]⟩

/-- On this complete four-singleton landscape, every strict trap has reward above half OPT. -/
theorem half_bound {w : Weights} (hc : Cone w) :
    0 < score w start ∧ ∀ a : Alignment, score w a < 2 * score w start := by
  have h0 := hc 0
  have hz : score w (competitor 0) = 0 := by
    simp [score, evaluate, pattern, edges, competitor, Fin.sum_univ_succ]
  rw [hz] at h0
  refine ⟨h0, ?_⟩
  have ht : score w target = score w (competitor 2) + score w (competitor 5) := by
    simp [score, evaluate, pattern, edges, target, competitor, Fin.sum_univ_succ]
  have hx : score w crossed = score w (competitor 3) + score w (competitor 4) := by
    simp [score, evaluate, pattern, edges, crossed, competitor, Fin.sum_univ_succ]
  intro a
  rcases classify_all a with h | h | h | ⟨i, h⟩
  · rw [score_of_pattern h]; linarith
  · rw [score_of_pattern h, ht]; have h2 := hc 2; have h5 := hc 5; linarith
  · rw [score_of_pattern h, hx]; have h3 := hc 3; have h4 := hc 4; linarith
  · rw [score_of_pattern h]; have hi := hc i; linarith

/-- Every reward ratio strictly between one half and one occurs in a strict trap. -/
theorem every_ratio (r : ℝ) (hr : (1 / 2 : ℝ) < r) (hr1 : r < 1) :
    Cone (paramWeights r 1 (r + 1)) ∧
    (∀ a : Alignment, score (paramWeights r 1 (r + 1)) a ≤ 2) ∧
    score (paramWeights r 1 (r + 1)) target = 2 ∧
    score (paramWeights r 1 (r + 1)) start /
      score (paramWeights r 1 (r + 1)) target = r := by
  have hpos : 0 < r := by linarith
  have htwo : (1 : ℝ) < 2 * r := by linarith
  have hg := family_global_optimum r 1 (r + 1) hpos hr1 htwo (le_refl _)
  have hn := family_named_scores r 1 (r + 1)
  refine ⟨family_cone r 1 (r + 1) hpos hr1 htwo (le_refl _), ?_, ?_, ?_⟩
  · simpa using hg.2.2
  · simpa using hn.2.1
  · rw [hn.1, hn.2.1]; norm_num; ring


/-- Under the exact trap inequalities, only the three perfect matchings can be global. -/
theorem global_formula {w : Weights} (hc : Cone w) :
    IsGreatest {z : ℝ | ∃ a : Alignment, Packed a ∧ score w a = z}
      (max (score w start) (max (score w target) (score w crossed))) := by
  constructor
  · have hp0 : Packed start := finite_witnesses.1
    have hp1 : Packed target := finite_witnesses.2.2.1
    have hp2 : Packed crossed := by decide
    by_cases h01 : score w start ≤ score w target
    · by_cases h12 : score w target ≤ score w crossed
      · exact ⟨crossed, hp2, by rw [max_eq_right h12, max_eq_right (le_trans h01 h12)]⟩
      · exact ⟨target, hp1, by rw [max_eq_left (le_of_not_ge h12), max_eq_right h01]⟩
    · by_cases h02 : score w start ≤ score w crossed
      · have h12 : score w target ≤ score w crossed := le_trans (le_of_not_ge h01) h02
        exact ⟨crossed, hp2, by rw [max_eq_right h12, max_eq_right h02]⟩
      · have hb : max (score w target) (score w crossed) ≤ score w start :=
          max_le (le_of_not_ge h01) (le_of_not_ge h02)
        exact ⟨start, hp0, by rw [max_eq_left hb]⟩
  · rintro z ⟨a, _, rfl⟩
    have h0 := le_max_left (score w start) (max (score w target) (score w crossed))
    have h1 := le_trans (le_max_left (score w target) (score w crossed))
      (le_max_right (score w start) (max (score w target) (score w crossed)))
    have h2 := le_trans (le_max_right (score w target) (score w crossed))
      (le_max_right (score w start) (max (score w target) (score w crossed)))
    rcases classify_all a with h | h | h | ⟨i, h⟩
    · rw [score_of_pattern h]; exact h0
    · rw [score_of_pattern h]; exact h1
    · rw [score_of_pattern h]; exact h2
    · rw [score_of_pattern h]; exact le_trans (le_of_lt (hc i)) h0

/-- Full six-dimensional robustness around the explicit integer matrix. -/
theorem robust_ball (w : Weights)
    (hw : ∀ e : Fin 6, |w e - paramWeights 2 3 5 e| < (1 / 3 : ℝ)) :
    Cone w ∧ score w start < score w target ∧
      (∀ a : Alignment, score w a ≤ score w target) := by
  have h0 := abs_lt.mp (hw 0)
  have h1 := abs_lt.mp (hw 1)
  have h2 := abs_lt.mp (hw 2)
  have h3 := abs_lt.mp (hw 3)
  have h4 := abs_lt.mp (hw 4)
  have h5 := abs_lt.mp (hw 5)
  norm_num [paramWeights] at h0 h1 h2 h3 h4 h5
  have hc : Cone w := by
    intro i
    fin_cases i <;>
      simp [score, evaluate, pattern, edges, competitor, start, Fin.sum_univ_succ] <;> linarith
  have hs : score w start < score w target := by
    simp [score, evaluate, pattern, edges, start, target, Fin.sum_univ_succ]
    linarith
  have hx : score w crossed ≤ score w target := by
    simp [score, evaluate, pattern, edges, crossed, target, Fin.sum_univ_succ]
    linarith
  refine ⟨hc, hs, ?_⟩
  intro a
  rcases classify_all a with h | h | h | ⟨i, h⟩
  · rw [score_of_pattern h]; exact le_of_lt hs
  · rw [score_of_pattern h]
  · rw [score_of_pattern h]; exact hx
  · rw [score_of_pattern h]; exact le_trans (le_of_lt (hc i)) (le_of_lt hs)

/-- Radius 1/3 is sharp: this boundary perturbation creates an equally good exit. -/
theorem robust_radius_sharp : ∃ w : Weights,
    (∀ e : Fin 6, |w e - paramWeights 2 3 5 e| ≤ (1 / 3 : ℝ)) ∧ ¬ Cone w := by
  let w : Weights := ![5 / 3, 10 / 3, -5, -5, 3, 5 / 3]
  refine ⟨w, ?_, ?_⟩
  · intro e
    fin_cases e <;> norm_num [w, paramWeights]
  · intro hc
    have h := hc 2
    norm_num [score, evaluate, pattern, edges, competitor, start, w, Fin.sum_univ_succ] at h

/-- A finite concrete witness, including every possible split and merged ordering. -/
theorem concrete_counterexample :
    StrictTrap (paramWeights 2 3 5) ∧
    score (paramWeights 2 3 5) start = 4 ∧
    score (paramWeights 2 3 5) target = 6 ∧
    ∀ a : Alignment, score (paramWeights 2 3 5) a ≤ 6 := by
  have hc := family_cone 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hn := family_named_scores 2 3 5
  have hg := family_global_optimum 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(strictTrap_iff_cone _).mpr hc, by simpa using hn.1,
    by simpa using hn.2.1, by simpa using hg.2.2⟩

end RefinementTrap
