import BestSplitCuts.Selection

namespace BestSplitCuts
open scoped BigOperators

private theorem path_bound : ∀ a b c d : Bool,
    cutBit a b + cutBit b c + cutBit c d ≤ 2 + cutBit a d := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [cutBit]

private theorem path_attained : ∀ a d : Bool,
    cutBit a (!a) + cutBit (!a) (!d) + cutBit (!d) d = 2 + cutBit a d := by
  intro a d
  cases a <;> cases d <;> norm_num [cutBit]

variable {V E : Type*} [Fintype E]

theorem cutValue_nonneg (u v : E → V) (x : V → Bool) : 0 ≤ cutValue u v x := by
  exact Finset.sum_nonneg (fun _ _ => cutBit_nonneg _ _)

/-- Every original edge is replaced by a length-three path, with an exact
two-unit baseline and at most one additional unit for crossing endpoints. -/
theorem lift_bound (u v : E → V) (x : LiftVertex V E → Bool) :
    liftCutValue u v x ≤ 2 * Fintype.card E + cutValue u v (fun a => x (.original a)) := by
  calc
    liftCutValue u v x ≤ ∑ e, (2 + cutBit (x (.original (u e))) (x (.original (v e)))) := by
      apply Finset.sum_le_sum
      intro e _
      exact path_bound _ _ _ _
    _ = _ := by simp [cutValue, Finset.sum_add_distrib]; ring

/-- Every original cut has an explicitly constructed attaining extension. -/
theorem lift_attained (u v : E → V) (x : V → Bool) :
    liftCutValue u v (extendCut u v x) = 2 * Fintype.card E + cutValue u v x := by
  unfold liftCutValue
  simp only [extendCut]
  simp_rw [path_attained]
  simp [cutValue, Finset.sum_add_distrib] <;> ring

theorem extension_proper [Nonempty E] (u v : E → V) (x : V → Bool) :
    Proper (extendCut u v x) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  refine ⟨.original (u e), .left e, ?_⟩
  cases h : x (u e) <;> simp [extendCut, h]

/-- An exact threshold reduction; no optimum-value oracle is assumed. -/
theorem cut_threshold [Nonempty E] (u v : E → V) (k : ℚ) :
    (∃ x : V → Bool, k ≤ cutValue u v x) ↔
    (∃ y : LiftVertex V E → Bool, Proper y ∧
      2 * Fintype.card E + k ≤ liftCutValue u v y) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨extendCut u v x, extension_proper u v x, ?_⟩
    rw [lift_attained]
    linarith
  · rintro ⟨y, _, hy⟩
    refine ⟨fun a => y (.original a), ?_⟩
    have hb := lift_bound u v y
    linarith

/-- All constructed pairs join different letters of a fixed three-letter alphabet. -/
theorem lifted_colours (u v : E → V) (q : E × Fin 3) :
    colour (liftFirst u v q) ≠ colour (liftSecond u v q) := by
  rcases q with ⟨e, j⟩
  fin_cases j <;> norm_num [colour, liftFirst, liftSecond]

/-- The sparse SP construction has no self-pairs. -/
theorem lifted_no_loops (u v : E → V) (q : E × Fin 3) :
    liftFirst u v q ≠ liftSecond u v q := by
  intro h
  exact lifted_colours u v q (congrArg colour h)

/-- No unordered row pair is repeated.  Thus every nonzero SP weight is one. -/
theorem lifted_no_parallel (u v : E → V) (q r : E × Fin 3)
    (h : (liftFirst u v q = liftFirst u v r ∧ liftSecond u v q = liftSecond u v r) ∨
      (liftFirst u v q = liftSecond u v r ∧ liftSecond u v q = liftFirst u v r)) : q = r := by
  rcases q with ⟨e, i⟩
  rcases r with ⟨f, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [liftFirst, liftSecond] at h ⊢ <;> aesop

theorem lifted_baseline (u v : E → V) :
    baseline (liftedModel u v) = 9 * Fintype.card E := by
  simp [baseline, liftedModel, labelledModel, uniformCost, lifted_colours,
    Fintype.card_prod] <;> ring

/-- The cut gain is the ordinary unweighted cut of the tripartite graph. -/
theorem lifted_gain (u v : E → V) (x : LiftVertex V E → Bool) :
    cutGain (liftedModel u v) x = liftCutValue u v x := by
  unfold cutGain liftedModel labelledModel
  simp only [uniformCost, lifted_colours, ↓reduceIte, one_mul]
  norm_num only
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, liftFirst, liftSecond, liftCutValue]

theorem lifted_split_cost (u v : E → V) (x : LiftVertex V E → Bool) :
    splitCost (liftedModel u v) x = 9 * Fintype.card E - liftCutValue u v x := by
  have hn : 0 ≤ liftCutValue u v x := by
    apply Finset.sum_nonneg
    intro e _
    exact add_nonneg (add_nonneg (cutBit_nonneg _ _) (cutBit_nonneg _ _)) (cutBit_nonneg _ _)
  rw [splitCost_formula, lifted_baseline, lifted_gain, max_eq_right hn]

/-- Literal alignment decision equivalence.  Each proper split has just three
possible profile alignments, yet choosing the split solves the input Max-Cut. -/
theorem alignment_threshold [Nonempty E] (u v : E → V) (k : ℚ) :
    (∃ x : V → Bool, k ≤ cutValue u v x) ↔
    (∃ y : LiftVertex V E → Bool, Proper y ∧
      ∃ p, Legal p ∧ literalCost (liftedModel u v) y p ≤ 7 * Fintype.card E - k) := by
  rw [cut_threshold u v k]
  constructor
  · rintro ⟨y, hy, hcut⟩
    obtain ⟨p, hp, heq⟩ := (splitCost_exact (liftedModel u v) y).2
    refine ⟨y, hy, p, hp, ?_⟩
    rw [heq, lifted_split_cost]
    linarith
  · rintro ⟨y, hy, p, hp, hcost⟩
    refine ⟨y, hy, ?_⟩
    have hb := (splitCost_exact (liftedModel u v) y).1 p hp
    rw [lifted_split_cost] at hb
    linarith

/-- An optimal original cut gives an explicitly attaining literal profile path,
with a lower bound against every proper split and every legal path. -/
theorem optimum_transfer [Nonempty E] (u v : E → V) (x : V → Bool)
    (hx : ∀ z : V → Bool, cutValue u v z ≤ cutValue u v x) :
    Proper (extendCut u v x) ∧
    literalCost (liftedModel u v) (extendCut u v x) [.H, .V] =
      7 * Fintype.card E - cutValue u v x ∧
    ∀ y : LiftVertex V E → Bool, Proper y → ∀ p, Legal p →
      7 * Fintype.card E - cutValue u v x ≤ literalCost (liftedModel u v) y p := by
  refine ⟨extension_proper u v x, ?_, ?_⟩
  · rw [(separated_cost _ _).1, lifted_baseline, lifted_gain, lift_attained]
    ring
  · intro y _ p hp
    have hb := (splitCost_exact (liftedModel u v) y).1 p hp
    rw [lifted_split_cost] at hb
    have hl := lift_bound u v y
    have hm := hx (fun a => y (.original a))
    linarith

/-- Fixed mismatch3 scoring is a metric on the residue alphabet.  The gap cost
one is not compatible with the triangle inequality through the gap symbol. -/
theorem uniform_triangle {A : Type*} [DecidableEq A] (a b c : A) :
    uniformCost a c ≤ uniformCost a b + uniformCost b c := by
  by_cases hab : a = b
  · subst b; simp [uniformCost]
  by_cases hbc : b = c
  · subst c; simp [uniformCost]
  simp [uniformCost, hab, hbc] <;> split_ifs <;> norm_num

end BestSplitCuts
