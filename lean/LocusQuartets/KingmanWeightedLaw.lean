module

public import LocusQuartets.KingmanMenu

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman

open Root

variable {p : Pattern} {m i j k n : ℕ}

/-- For every test of the common-tree contrast, rotation of the two
competing splits preserves its expectation. The first mark can have
different multiplicities in different ancestral lineages. -/
theorem Ordinary.weighted_cycle (h : Ordinary p m i j k) (w : ℕ → ℕ)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    testScores m (weightedScore p m w agg) (cycleSplit a) (cycleSplit b) f =
      testScores m (weightedScore p m w agg) a b f := by
  let g := weightedScore p m w agg
  let v (t : Tree) := f ((g a t : ℝ) - g b t)
  have hr := pairEval_relabel (rotate i j k) v m
  rw [h.fixed] at hr
  simp only [v, g, Function.comp_def, h.weighted_rotate] at hr
  rw [testScores_pairEval h.pos, testScores_pairEval h.pos]
  exact hr

theorem Ordinary.weighted_cycle_law (h : Ordinary p m i j k) (w : ℕ → ℕ)
    (agg : Bool) (f : ℝ → ℝ) :
    let g := weightedScore p m w agg
    testScores m g .xy .xz f =
      (testScores m g .xy .xz f + testScores m g .xz .xw f + testScores m g .xw .xy f) / 3 := by
  intro g
  have h₁ : testScores m g .xy .xz f = testScores m g .xz .xw f :=
    h.weighted_cycle w agg .xz .xw f
  have h₂ : testScores m g .xz .xw f = testScores m g .xw .xy f :=
    h.weighted_cycle w agg .xw .xy f
  linarith

/-- The number of distinct carriers bounds the number of anchors. Counting
copies separately requires the sum of their multiplicities. -/
theorem Ordinary.weighted_report (h : Ordinary p m i j k) (w : ℕ → ℕ)
    (agg : Bool) (hw : (if agg then (carriers p m).card else ∑ a ∈ carriers p m, w a) ≤ n+1) :
    BoundedReport m n (weightedScore p m w agg) := by
  intro t ht s
  exact (h.weighted_bound w agg s ht).trans (hw.trans (Nat.le_self_pow (by decide) _))

/-- A distribution of reports realizing both the original and rotated tests,
using the same root merger history for every copy choice. -/
theorem Ordinary.weighted_menu (h : Ordinary p m i j k) (w : ℕ → ℕ)
    (agg : Bool) (hw : (if agg then (carriers p m).card else ∑ a ∈ carriers p m, w a) ≤ n+1) :
    ∃ d : Menu n, ∀ f, d.run f = testScores m (weightedScore p m w agg) .xy .xz f ∧
      d.cycle f = testScores m (weightedScore p m w agg) .xy .xz f :=
  cyclic_menu h.pos (h.weighted_report w agg hw) (h.weighted_cycle_law w agg)

theorem Ordinary.weighted_zero (h : Ordinary p m i j k) (w : ℕ → ℕ) (agg : Bool) :
    testScores m (weightedScore p m w agg) .xy .xz id = 0 := by
  let n := if agg then (carriers p m).card else ∑ a ∈ carriers p m, w a
  obtain ⟨d,hd⟩ := h.weighted_menu (n := n) w agg (Nat.le_succ n)
  rw [← (hd id).2, Menu.cycle_id]

/-- Every bounded rotation-invariant report law, including the unweighted
exclusion score, admits the same menu representation. -/
theorem Ordinary.menu (h : Ordinary p m i j k) (agg : Bool)
    (hc : (carriers p m).card ≤ n+1) :
    ∃ d : Menu n, ∀ f, d.run f = rootTest p m agg .xy .xz f ∧
      d.cycle f = rootTest p m agg .xy .xz f := by
  let g (s : Split) (t : Tree) := score p agg s t 0 1
  have hb : BoundedReport m n g := by
    intro t ht s
    exact (score_bound ht).trans (h.copies_card.le.trans (hc.trans (Nat.le_self_pow (by decide) _)))
  exact cyclic_menu h.pos hb (h.cycle_law agg)

end LocusQuartets.Kingman
