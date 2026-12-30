module

public import LocusQuartets.Root
public import LocusQuartets.RootEligibility
public import LocusQuartets.Reports

@[expose] public noncomputable section

namespace LocusQuartets.Root

/-- Evaluate a test of the quartet contrast on one rooted genealogy. -/
def outcome (p : Pattern) (agg : Bool) (a b : Split) (f : ℝ → ℝ) (t : Tree) : ℝ :=
  f ((score p agg a t 0 1 : ℝ) - score p agg b t 0 1)

/-- The root score experiment is exactly the uniform successive-pair process. -/
theorem rootTest_pairEval (p : Pattern) (m : ℕ) (agg : Bool) (a b : Split)
    (f : ℝ → ℝ) (hm : 0 < m) :
    rootTest p m agg a b f = pairEval (outcome p agg a b f) (size m) (initial m) := by
  rw [pairEval_initial _ _ hm]
  rfl

theorem rootTest_ranked (p : Pattern) (m : ℕ) (agg : Bool) (a b : Split)
    (f : ℝ → ℝ) (hm : 0 < m) :
    rootTest p m agg a b f =
      Kingman.ranked (Kingman.forestTest (outcome p agg a b f) (initial m)) (size m) [] := by
  rw [Kingman.ranked_initial, rootTest_pairEval _ _ _ _ _ _ hm]

/-- Extra unmarked slots may undergo an arbitrary number of invisible mergers
before the next merger between two visible lineages. -/
theorem rootTest_restricted (p : Pattern) (m n : ℕ) (agg : Bool) (a b : Split)
    (f : ℝ → ℝ) (hm : 0 < m) (hn : size m ≤ n) (rule : Kingman.MaskRule) :
    rootTest p m agg a b f =
      Kingman.restricted (Kingman.forestTest (outcome p agg a b f) (initial m))
        rule n (size m) hn [] [] := by
  rw [Kingman.restricted_initial, rootTest_pairEval _ _ _ _ _ _ hm]

private theorem outcome_project {p : Pattern} {k : ℕ} (h : Kingman.Supports p k)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) (t : Tree) (ht : 0 < t.mask &&& k) :
    Kingman.lifted k (outcome p agg a b f) t = outcome p agg a b f t := by
  have hn : Kingman.prune k t ≠ none := by
    intro he
    rw [← Kingman.mask_prune, he] at ht
    exact Nat.lt_irrefl 0 ht
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp hn
  have hu' : Kingman.project k t = some (Kingman.orient u) := by
    simp [Kingman.project, hu]
  have ha := Kingman.score_project h agg a t 0 1
  have hb := Kingman.score_project h agg b t 0 1
  simp only [hu', Kingman.scoreOf] at ha hb
  simp [Kingman.lifted, hu', outcome, ha, hb]

/-- The full law of the score contrast is unchanged on deleting any
collection of lineages outside the mark and conflict masks. -/
theorem rootTest_projection {p : Pattern} {k m : ℕ} (h : Kingman.Supports p k)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) (hm : 0 < m &&& k) :
    rootTest p m agg a b f = rootTest p (m &&& k) agg a b f := by
  have hpos : 0 < m := hm.trans_le Nat.and_le_left
  rw [rootTest_pairEval _ _ _ _ _ _ hm, ← Kingman.initial_projection,
    pairEval_initial _ m hpos, rootTest]
  congr 2
  apply List.map_congr_left
  intro v hv
  have hv' : v.2.mask = m := shape_mask (List.mem_map_of_mem (f := Prod.snd) hv)
  rw [outcome_project h agg a b f _ (by rwa [hv'])]
  rfl

theorem doubles_projection {m : ℕ} {p q : Bool} (h : m &&& 255 = mask p q)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    rootTest doubles m agg a b f = rootTest doubles (mask p q) agg a b f := by
  have hm : 0 < m &&& 255 := by rw [h]; cases p <;> cases q <;> decide
  rw [rootTest_projection Kingman.doubles_support _ _ _ _ hm, h]

theorem central_projection {m : ℕ} {extra : Bool} (h : m &&& 63 = centralMask extra)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    rootTest central m agg a b f = rootTest central (centralMask extra) agg a b f := by
  have hm : 0 < m &&& 63 := by rw [h]; cases extra <;> decide
  rw [rootTest_projection Kingman.central_support _ _ _ _ hm, h]


/-- Tally the accepted copy selections, identifying equal anchor
addresses for the per-locus convention. -/
def selectionScore (p : Pattern) (agg : Bool) (s : Split) (t : Tree) :=
  if agg then (locusClasses p s t).card else (eligibleCopies p s t).card

def selectionTest (p : Pattern) (agg : Bool) (a b : Split) (f : ℝ → ℝ) (t : Tree) : ℝ :=
  f ((selectionScore p agg a t : ℝ) - selectionScore p agg b t)

theorem selectionScore_eq {t : Tree} {m : ℕ} (ht : t.On m) (p : Pattern) (agg : Bool) (s : Split) :
    selectionScore p agg s t = score p agg s t 0 1 := by
  cases agg
  · exact (score_exclusion ht).symm
  · exact (score_locus ht).symm

/-- Enumerating the chosen copies and testing triple ancestors on a Kingman
tree gives the distribution used in the score experiment. -/
theorem ranked_selections (p : Pattern) (m : ℕ) (agg : Bool) (a b : Split)
    (f : ℝ → ℝ) (hm : 0 < m) :
    Kingman.ranked (Kingman.forestTest (selectionTest p agg a b f) (initial m)) (size m) [] =
      rootTest p m agg a b f := by
  rw [Kingman.ranked_initial, pairEval_initial _ _ hm, rootTest]
  congr 2
  apply List.map_congr_left
  intro v hv
  have ht : v.2.On m := shape_on (List.mem_map_of_mem (f := Prod.snd) hv)
  rw [selectionTest, selectionScore_eq ht, selectionScore_eq ht]

theorem ranked_doubles_selections {m : ℕ} {p q : Bool} (h : m &&& 255 = mask p q)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    Kingman.ranked (Kingman.forestTest (selectionTest doubles agg a b f) (initial m)) (size m) [] =
      rootTest doubles (mask p q) agg a b f := by
  have hm : 0 < m &&& 255 := by rw [h]; cases p <;> cases q <;> decide
  rw [ranked_selections _ _ _ _ _ _ (hm.trans_le Nat.and_le_left), doubles_projection h]

theorem ranked_central_selections {m : ℕ} {extra : Bool} (h : m &&& 63 = centralMask extra)
    (agg : Bool) (a b : Split) (f : ℝ → ℝ) :
    Kingman.ranked (Kingman.forestTest (selectionTest central agg a b f) (initial m)) (size m) [] =
      rootTest central (centralMask extra) agg a b f := by
  have hm : 0 < m &&& 63 := by rw [h]; cases extra <;> decide
  rw [ranked_selections _ _ _ _ _ _ (hm.trans_le Nat.and_le_left), central_projection h]

end LocusQuartets.Root
