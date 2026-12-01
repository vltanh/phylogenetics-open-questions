module
public import QuartetSensitivity.Results
public section
open scoped Classical

namespace QuartetSensitivityChallenge
open QuartetSensitivity

theorem generation (S : Clade) :
    (trees S.card S).Nodup ∧ ∀ t, t ∈ trees S.card S ↔ canonical t ∧ leaves t = S :=
  QuartetSensitivity.generation S

theorem marking_forks (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (t : Tree) (ht : t ∈ trees R.card R) :
    ((forks t).filter fun e => decide (marks e q)).length = (if displays t q then 2 else 0) :=
  QuartetSensitivity.marking_forks R r hr q hq t ht

theorem enumerate_optima (R : Clade) (r : ℕ) (hr : r ∉ R) (hn : 3 ≤ R.card)
    (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) :
    (retained w R.card R).Nodup ∧ ∀ t, t ∈ retained w R.card R ↔
      t ∈ trees R.card R ∧ ∀ u ∈ trees R.card R, score w u ≤ score w t :=
  QuartetSensitivity.enumerate_optima R r hr hn w hw

theorem forced_optimum (R : Clade) (r : ℕ) (hr : r ∉ R) (hn : 3 ≤ R.card)
    (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) (e : Fork) (he : e ∈ universeForks R) :
    forced w R e =
      optimum ((trees R.card R).filter fun t => decide (e ∈ forks t)) (fun t => 2 * score w t) :=
  QuartetSensitivity.forced_optimum R r hr hn w hw e he

theorem conditional_optimum (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R)) :
    conditional w R q = (restricted w R q).map (fun p => (2*p.1, 2*p.2)) :=
  QuartetSensitivity.conditional_optimum R r hr q hq w hw

theorem update_four (R : Clade) (r : ℕ) (hr : r ∉ R) (q : Quartet)
    (hq : valid q (insert r R)) (w : Votes) (hw : ∀ v ∈ w, valid v.1 (insert r R))
    (δ : Quartet → ℤ) :
    optimum (trees R.card R) (score (w ++ (resolutions q).map (fun p => (p, δ p)))) =
      combine ((resolutions q).map fun p => times (restricted w R p) (observe (δ p))) :=
  QuartetSensitivity.update_four R r hr q hq w hw δ

end QuartetSensitivityChallenge
