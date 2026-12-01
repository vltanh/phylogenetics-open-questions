module
public import QuintetAmalgamation.Main

open scoped NNReal

/-! Exact Challenge signatures, proved from the independently imported library. -/

@[expose] public section

namespace QuintetAmalgamationChallenge

open QuintetAmalgamation
variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Theorem 1: unrestricted unique-center identity, `thm:center`. -/
theorem quintet_locality (pick : α → Option Five) (t : QuintetAmalgamation.Tree α)
    (hnodup : (t.labels.filterMap pick).Nodup)
    (hfull : selectedLeaves pick t = Finset.univ) :
    selectedCenters pick t = if Displays (Tree.prune pick t) then 1 else 0 := by
  exact QuintetAmalgamation.quintet_locality pick t hnodup hfull

/-- Theorem 1: weighted identity, `thm:center`. -/
theorem weighted_quintet_locality (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (t : QuintetAmalgamation.Tree α) (hnodup : ∀ i, (t.labels.filterMap (pick i)).Nodup)
    (hfull : ∀ i, selectedLeaves (pick i) t = Finset.univ) :
    t.score (quintetWeight pick w) = displayScore pick w t := by
  exact QuintetAmalgamation.weighted_quintet_locality pick w t hnodup hfull

/-- Theorem 1: anchored identity under valid input, `thm:center`. -/
theorem anchored_score_of_valid (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (anchor : α) (A : Finset α) (t : QuintetAmalgamation.Tree α)
    (ht : t.Good) (hn : t ≠ Tree.empty) (hA : t.leaves = A) (ha : anchor ∉ A)
    (hinj : ∀ i, SelectorInjective (pick i))
    (hfull : ∀ i, selectSet (pick i) ({anchor} ∪ A) = Finset.univ) :
    t.score (quintetWeight pick w) = displayScore pick w (Tree.fork (.leaf anchor) t) := by
  exact QuintetAmalgamation.anchored_score_of_valid pick w anchor A t ht hn hA ha hinj hfull

/-- Theorem 2: exact feasibility, `thm:dp`. -/
theorem dp_feasible_iff (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0)
    (fuel : ℕ) (A : Finset α) (hsize : A.card ≤ fuel) :
    dp C W fuel A ≠ ⊥ ↔ ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A := by
  exact QuintetAmalgamation.dp_feasible_iff C W fuel A hsize

/-- Theorem 2: attained constrained optimum, `thm:dp`. -/
theorem dp_optimal (C : Finset (Finset α)) (W : Finset α → Finset α → ℝ≥0)
    (fuel : ℕ) (A : Finset α) (hsize : A.card ≤ fuel) (h : dp C W fuel A ≠ ⊥) :
    ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A ∧
      (t.score W : WithBot ℝ≥0) = dp C W fuel A ∧
      ∀ u : QuintetAmalgamation.Tree α, Allowed C u → u.leaves = A → u.score W ≤ t.score W := by
  exact QuintetAmalgamation.dp_optimal C W fuel A hsize h

/-- Theorem 2: intact-quintet optimizer with anchor, `thm:dp`. -/
theorem anchored_dp_optimal [Fintype ι]
    (C : Finset (Finset α)) (pick : ι → α → Option Five) (w : ι → ℝ≥0)
    (anchor : α) (A : Finset α) (fuel : ℕ)
    (ha : anchor ∉ A) (hinj : ∀ i, SelectorInjective (pick i))
    (hfull : ∀ i, selectSet (pick i) ({anchor} ∪ A) = Finset.univ)
    (hsize : A.card ≤ fuel) (h : dp C (quintetWeight pick w) fuel A ≠ ⊥) :
    ∃ t : QuintetAmalgamation.Tree α, Allowed C t ∧ t.leaves = A ∧
      (t.score (quintetWeight pick w) : WithBot ℝ≥0) =
        dp C (quintetWeight pick w) fuel A ∧
      ∀ u : QuintetAmalgamation.Tree α, Allowed C u → u.leaves = A →
        displayScore pick w (Tree.fork (.leaf anchor) u) ≤
          displayScore pick w (Tree.fork (.leaf anchor) t) := by
  exact QuintetAmalgamation.anchored_dp_optimal C pick w anchor A fuel ha hinj hfull hsize h

open QuintetAmalgamation.QuartetReduction

/-- Theorem 3: incidence semantics, `thm:representation`. -/
theorem incidence_semantics (i j : Fin 15) :
    incidence i j = if restrictQuartet i (center j) = quartet j then 1 else 0 := by
  exact QuintetAmalgamation.QuartetReduction.incidence_semantics i j

/-- Theorem 3: exact representability criterion, `thm:representation`. -/
theorem representable_iff_balanced (w : Scores) :
    (∃ a : Scores, transfer a = w) ↔ Balanced w := by
  exact QuintetAmalgamation.QuartetReduction.representable_iff_balanced w

/-- Theorem 3: constructive inverse, `thm:representation`. -/
theorem transfer_inverse (w : Scores) (h : Balanced w) :
    transfer (inverse w) = w := by
  exact QuintetAmalgamation.QuartetReduction.transfer_inverse w h

/-- Theorem 3: rank eleven, `thm:representation`. -/
theorem incidence_rank : incidence.rank = 11 := by
  exact QuintetAmalgamation.QuartetReduction.incidence_rank

/-- Theorem 3: group shifts preserve rankings, `thm:representation`. -/
theorem transfer_blockShift (a : Scores) (d : Fin 5 → ℝ) (i : Fin 15) :
    transfer (blockShift a d) i = transfer a i + ∑ c, d c := by
  exact QuintetAmalgamation.QuartetReduction.transfer_blockShift a d i

/-- Theorem 3: nonnegative shifted weights exist, `thm:representation`. -/
theorem exists_nonnegative_shift (a : Scores) :
    ∃ d : Fin 5 → ℝ,
      (∀ j, 0 ≤ blockShift a d j) ∧
      ∀ i, transfer (blockShift a d) i = transfer a i + ∑ c, d c := by
  exact QuintetAmalgamation.QuartetReduction.exists_nonnegative_shift a

/-- Theorem 4: nonnegative input, `thm:failure`. -/
theorem counterexample_nonnegative (i : Fin 15) : 0 ≤ counterexample i := by
  exact QuintetAmalgamation.QuartetReduction.counterexample_nonnegative i

/-- Theorem 4: intact optimum equals one, `thm:failure`. -/
theorem counterexample_direct_optimum :
    (∀ i, counterexample i ≤ 1) ∧ counterexample 3 = 1 := by
  exact QuintetAmalgamation.QuartetReduction.counterexample_direct_optimum

/-- Theorem 4: complete expanded score vector, `thm:failure`. -/
theorem counterexample_expanded_values :
    expandedScores counterexample =
      ![12, 4, 4, 10, 5, 5, 10, 5, 5, 5, 5, 10, 5, 5, 10] := by
  exact QuintetAmalgamation.QuartetReduction.counterexample_expanded_values

/-- Theorem 4: unique expanded maximizer, `thm:failure`. -/
theorem counterexample_expanded_unique (i : Fin 15) (h : i ≠ 0) :
    expandedScores counterexample i < expandedScores counterexample 0 := by
  exact QuintetAmalgamation.QuartetReduction.counterexample_expanded_unique i h

/-- Theorem 4: no positive multiplicative guarantee, `thm:failure`. -/
theorem counterexample_no_positive_approximation (ratio : ℝ) (hr : 0 < ratio)
    (chosen : Fin 15)
    (hmax : ∀ i, expandedScores counterexample i ≤ expandedScores counterexample chosen) :
    counterexample chosen < ratio * counterexample 3 := by
  exact QuintetAmalgamation.QuartetReduction.counterexample_no_positive_approximation ratio hr chosen hmax

end QuintetAmalgamationChallenge
