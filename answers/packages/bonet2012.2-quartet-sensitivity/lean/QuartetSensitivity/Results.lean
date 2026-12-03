module
public import QuartetSensitivity.Defs
public section
open scoped Classical

namespace QuartetSensitivity

/-- Representation bridge. Ordered generation covers each canonical labelled tree exactly once. -/
theorem generation (S : Clade) :
    (trees S.card S).Nodup ∧ ∀ t, t ∈ trees S.card S ↔ canonical t ∧ leaves t = S := by
  sorry

/-- Lemma 1. The two marking forks are counted using an independent split test. -/
theorem marking_forks (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (t : Tree) (ht : t ∈ trees R.card R) :
    ((forks t).filter fun e => decide (marks e q)).length = (if displays t q then 2 else 0) := by
  sorry

/-- The tied inside recurrence enumerates the full optimum in the specified outgroup encoding. -/
theorem enumerate_optima (R : Clade) (r : ℕ) (hr : r ∉ R) (hn : 3 ≤ R.card)
    (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) :
    (retained w R.card R).Nodup ∧ ∀ t, t ∈ retained w R.card R ↔
      t ∈ trees R.card R ∧ ∀ u ∈ trees R.card R, score w u ≤ score w t := by
  sorry

/-- Lemma 2. A forced fork's context product gives its exact doubled optimum and count. -/
theorem forced_optimum (R : Clade) (r : ℕ) (hr : r ∉ R) (hn : 3 ≤ R.card)
    (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) (e : Fork) (he : e ∈ universeForks R) :
    forced w R e =
      optimum ((trees R.card R).filter fun t => decide (e ∈ forks t)) (fun t => 2 * score w t) := by
  sorry

/-- Theorem 3. The marked sum doubles both the conditional best score and its multiplicity. -/
theorem conditional_optimum (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) :
    conditional w R q = (restricted w R q).map (fun p => (2*p.1, 2*p.2)) := by
  sorry

/-- Corollary 4. Signed perturbations of the three votes translate disjoint score classes. -/
theorem update_four (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R))
    (δ : Quartet → ℤ) :
    optimum (trees R.card R) (score (w ++ (resolutions q).map (fun p => (p, δ p)))) =
      combine ((resolutions q).map fun p => times (restricted w R p) (observe (δ p))) := by
  sorry

end QuartetSensitivity
