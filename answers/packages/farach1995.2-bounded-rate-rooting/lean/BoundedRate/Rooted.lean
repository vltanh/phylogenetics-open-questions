import BoundedRate.Defs

namespace BoundedRate

theorem interval_sum (a b c d h : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (∃ u, a ≤ u ∧ u ≤ b ∧ c ≤ h - u ∧ h - u ≤ d) ↔
      a + c ≤ h ∧ h ≤ b + d := by
  constructor
  · rintro ⟨u, hau, hub, hcu, hud⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    refine ⟨max a (h - d), le_max_left _ _, ?_, ?_, ?_⟩
    · exact max_le hab (by linarith)
    · have : max a (h - d) ≤ h - c := max_le (by linarith) (by linarith)
      linarith
    · have := le_max_right a (h - d)
      linarith

theorem depth_bounds (t : Tree) (ht : Nonnegative t) :
    0 ≤ minDepth t ∧ minDepth t ≤ maxDepth t := by
  induction t with
  | leaf i => simp [minDepth, maxDepth]
  | stem l t ih =>
    obtain ⟨hl, ht⟩ := ht
    obtain ⟨hm, hM⟩ := ih ht
    simp only [minDepth, maxDepth]
    constructor <;> linarith
  | fork a b ia ib =>
    obtain ⟨ha, hb⟩ := ht
    obtain ⟨ha0, haM⟩ := ia ha
    obtain ⟨hb0, hbM⟩ := ib hb
    exact ⟨le_min ha0 hb0, le_trans (min_le_left _ _) (le_trans haM (le_max_left _ _))⟩

theorem regular_nonnegative (t : Tree) (ht : Regular t) : Nonnegative t := by
  induction t with
  | leaf i => trivial
  | stem l t ih => exact ⟨ht.1, ih ht.2⟩
  | fork a b ia ib => exact ⟨ia ht.1, ib ht.2.1⟩

theorem clock_span (R : ℝ) (t : Tree) (ht : Clock R t) :
    maxDepth t ≤ R * minDepth t := by
  cases t with
  | leaf _ => simp [maxDepth, minDepth]
  | stem l t => exact ht.1
  | fork a b => exact ht.1

theorem clock_stem_iff (R l : ℝ) (hR : 1 ≤ R) (hl : 0 ≤ l) (t : Tree) :
    Clock R (.stem l t) ↔ Clock R t := by
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hs := clock_span R t h
    have hp := mul_nonneg (sub_nonneg.mpr hR) hl
    simp only [maxDepth, minDepth]
    nlinarith

/-- Theorem 1: the full feasible age interval, including all descendants. -/
theorem feasible_age_iff (R : ℝ) (hR : 1 ≤ R) (t : Tree)
    (ht : Nonnegative t) (h : ℝ) :
    Dates R t h ↔ Clock R t ∧ maxDepth t ≤ R * h ∧ h ≤ minDepth t := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  induction t generalizing h with
  | leaf i =>
    simp only [Dates, Clock, maxDepth, minDepth, true_and]
    constructor
    · intro hh
      subst h
      simp
    · rintro ⟨hl, hu⟩
      have h0 : 0 ≤ h := nonneg_of_mul_nonneg_right hl hRp
      linarith
  | stem l t ih =>
    obtain ⟨hl, ht⟩ := ht
    constructor
    · rintro ⟨u, hu, hlow, hhigh⟩
      obtain ⟨hc, hMu, hum⟩ := (ih ht u).mp hu
      refine ⟨(clock_stem_iff R l hR hl t).mpr hc, ?_, ?_⟩
      · simp only [maxDepth]
        nlinarith
      · simp only [minDepth]
        linarith
    · rintro ⟨hc, hMh, hhm⟩
      have hc' : Clock R t := hc.2
      have hab : maxDepth t / R ≤ minDepth t :=
        (div_le_iff₀ hRp).mpr (by simpa only [mul_comm] using clock_span R t hc')
      have hcd : l / R ≤ l := (div_le_iff₀ hRp).mpr (by nlinarith)
      have hlo : maxDepth t / R + l / R ≤ h := by
        rw [← add_div]
        apply (div_le_iff₀ hRp).mpr
        simpa only [maxDepth, add_comm, mul_comm] using hMh
      have hhi : h ≤ minDepth t + l := by
        simpa only [minDepth, add_comm] using hhm
      obtain ⟨u, hua, hub, huc, hud⟩ :=
        (interval_sum (maxDepth t / R) (minDepth t) (l / R) l h hab hcd).mpr ⟨hlo, hhi⟩
      refine ⟨u, (ih ht u).mpr ⟨hc', ?_, hub⟩, ?_, hud⟩
      · simpa only [mul_comm] using (div_le_iff₀ hRp).mp hua
      · simpa only [mul_comm] using (div_le_iff₀ hRp).mp huc
  | fork a b ia ib =>
    obtain ⟨ha, hb⟩ := ht
    constructor
    · rintro ⟨hda, hdb⟩
      obtain ⟨hca, hMa, hma⟩ := (ia ha h).mp hda
      obtain ⟨hcb, hMb, hmb⟩ := (ib hb h).mp hdb
      have hl : max (maxDepth a) (maxDepth b) ≤ R * h := max_le hMa hMb
      have hu : h ≤ min (minDepth a) (minDepth b) := le_min hma hmb
      refine ⟨⟨?_, hca, hcb⟩, hl, hu⟩
      exact le_trans hl (mul_le_mul_of_nonneg_left hu (le_of_lt hRp))
    · rintro ⟨hc, hl, hu⟩
      refine ⟨(ia ha h).mpr ⟨hc.2.1, ?_, ?_⟩,
        (ib hb h).mpr ⟨hc.2.2, ?_, ?_⟩⟩
      · exact le_trans (le_max_left _ _) hl
      · exact le_trans hu (min_le_left _ _)
      · exact le_trans (le_max_right _ _) hl
      · exact le_trans hu (min_le_right _ _)

theorem feasible_iff_clock (R : ℝ) (hR : 1 ≤ R) (t : Tree)
    (ht : Nonnegative t) : (∃ h, Dates R t h) ↔ Clock R t := by
  constructor
  · rintro ⟨h, hh⟩
    exact ((feasible_age_iff R hR t ht h).mp hh).1
  · intro hc
    exact ⟨minDepth t, (feasible_age_iff R hR t ht _).mpr
      ⟨hc, clock_span R t hc, le_rfl⟩⟩

theorem summary_depths (t : Tree) :
    (summary t).near = minDepth t ∧ (summary t).far = maxDepth t := by
  induction t with
  | leaf i => exact ⟨rfl, rfl⟩
  | stem l t ih => simp [summary, extend, minDepth, maxDepth, ih.1, ih.2]
  | fork a b ia ib => simp [summary, merge, minDepth, maxDepth, ia.1, ia.2, ib.1, ib.2]

theorem summary_need_one (t : Tree) : 1 ≤ (summary t).need := by
  induction t with
  | leaf i => exact le_rfl
  | stem l t ih => exact ih
  | fork a b ia ib =>
    exact le_trans ia (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Theorem 2: the three-number component summary exactly describes its rate requirement. -/
theorem summary_clock_iff (R : ℝ) (hR : 1 ≤ R) (t : Tree) (ht : Regular t) :
    Clock R t ↔ (summary t).need ≤ R := by
  induction t with
  | leaf i => simp [Clock, summary, leafSummary, hR]
  | stem l t ih =>
    rw [clock_stem_iff R l hR ht.1 t]
    exact ih ht.2
  | fork a b ia ib =>
    obtain ⟨ha, hb, hma, hmb⟩ := ht
    have hp : 0 < min (minDepth a) (minDepth b) := lt_min hma hmb
    rw [show (summary (.fork a b)).need =
      max (max (summary a).need (summary b).need)
        (max (maxDepth a) (maxDepth b) / min (minDepth a) (minDepth b)) by
          simp [summary, merge, (summary_depths a).1, (summary_depths a).2,
            (summary_depths b).1, (summary_depths b).2]]
    simp only [Clock, maxDepth, minDepth, max_le_iff, div_le_iff₀ hp,
      ia ha, ib hb]
    tauto

/-- A root-to-tip check alone misses a descendant obstruction, by arbitrarily large factors. -/
theorem root_only_insufficient (q : ℝ) (hq : 2 < q) :
    let t := Tree.stem (q * q) (Tree.fork (Tree.stem 1 (.leaf 0))
      (Tree.stem q (.leaf 1)))
    maxDepth t ≤ 2 * minDepth t ∧ ¬Clock 2 t := by
  dsimp
  have hq1 : 1 ≤ q := by linarith
  constructor
  · simp only [maxDepth, minDepth, add_zero, max_eq_right hq1, min_eq_left hq1]
    nlinarith
  · intro hh
    have hbad := hh.2.1
    simp only [maxDepth, minDepth, add_zero, max_eq_right hq1, min_eq_left hq1] at hbad
    linarith

/-- The descendant cherry forces the full lower bound stated in the paper example. -/
theorem descendant_rate_obstruction (q R : ℝ) (hq : 1 ≤ q)
    (hc : Clock R (Tree.stem (q * q) (Tree.fork (Tree.stem 1 (.leaf 0))
      (Tree.stem q (.leaf 1))))) : q ≤ R := by
  have hbad := hc.2.1
  simpa only [maxDepth, minDepth, add_zero, max_eq_right hq,
    min_eq_left hq, mul_one] using hbad

/-- Adding a matching pendant at the root keeps the obstruction on a positive tree
whose degree-one vertices are exactly the labelled tips. -/
theorem degree_two_root_obstruction (q : ℝ) (hq : 2 < q) :
    let old := Tree.stem (q * q) (Tree.fork (Tree.stem 1 (.leaf 0)) (Tree.stem q (.leaf 1)))
    let t := Tree.fork old (Tree.stem (q * q + 1) (.leaf 2))
    Positive t ∧ maxDepth t ≤ 2 * minDepth t ∧ ∀ R, Clock R t → q ≤ R := by
  dsimp only
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hqSquare : 0 < q * q := mul_pos hq0 hq0
  have hnear : 0 < q * q + 1 := by positivity
  have horder : q * q + 1 ≤ q * q + q := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [Positive, minDepth, min_eq_left hq1, hqSquare, hq0, hnear]
  · simp only [maxDepth, minDepth, add_zero, max_eq_right hq1, min_eq_left hq1,
      min_self, max_eq_left horder]
    nlinarith
  · intro R hR
    exact descendant_rate_obstruction q R hq1 hR.2.1

end BoundedRate
