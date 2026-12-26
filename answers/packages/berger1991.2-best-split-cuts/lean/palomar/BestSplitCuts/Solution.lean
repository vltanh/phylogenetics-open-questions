import Mathlib

namespace BestSplitCutsChallenge

section Defs
open scoped BigOperators

def cutBit (a b : Bool) : ℚ := if a = b then 0 else 1

def Proper {V : Type*} (x : V → Bool) : Prop := ∃ a b, x a ≠ x b

inductive Move
  | H | V | D
  deriving DecidableEq, Fintype

def consumed : List Move → ℕ × ℕ
  | [] => (0, 0)
  | .H :: p => ((consumed p).1 + 1, (consumed p).2)
  | .V :: p => ((consumed p).1, (consumed p).2 + 1)
  | .D :: p => ((consumed p).1 + 1, (consumed p).2 + 1)

/-- One nonempty profile column on each side. -/
def Legal (p : List Move) : Prop := consumed p = (1, 1)

/-- Output-column time of the sole column on either side.  Its value on a path
that fails to consume that side is irrelevant; all score theorems use Legal. -/
def firstTime (left : Bool) : List Move → ℕ
  | [] => 0
  | .D :: _ => 1
  | .H :: p => if left then 1 else firstTime left p + 1
  | .V :: p => if left then firstTime left p + 1 else 1

structure PairModel (V E : Type*) where
  first : E → V
  second : E → V
  weight : E → ℚ
  substitution : E → ℚ
  gap : ℚ

variable {V E : Type*} [Fintype E]

def baseline (M : PairModel V E) : ℚ := ∑ e, M.weight e * M.substitution e

/-- Literal SP cost: coincident row letters pay substitution; different column
times pay two single-residue gaps.  Gap-gap columns have zero contribution. -/
def literalCost (M : PairModel V E) (x : V → Bool) (p : List Move) : ℚ :=
  ∑ e, M.weight e *
    (if firstTime (x (M.first e)) p = firstTime (x (M.second e)) p
      then M.substitution e else 2 * M.gap)

def cutGain (M : PairModel V E) (x : V → Bool) : ℚ :=
  ∑ e, M.weight e * (M.substitution e - 2 * M.gap) *
    cutBit (x (M.first e)) (x (M.second e))

def splitCost (M : PairModel V E) (x : V → Bool) : ℚ :=
  min (baseline M) (baseline M - cutGain M x)

def cutValue (u v : E → V) (x : V → Bool) : ℚ :=
  ∑ e, cutBit (x (u e)) (x (v e))

def uniformCost {A : Type*} [DecidableEq A] (a b : A) : ℚ :=
  if a = b then 0 else 3

def labelledModel {A : Type*} [DecidableEq A]
    (u v : E → V) (w : E → ℚ) (label : V → A) : PairModel V E :=
  ⟨u, v, w, fun e => uniformCost (label (u e)) (label (v e)), 1⟩

/-- Vertices introduced by the three-edge subdivision of every original edge. -/
inductive LiftVertex (V E : Type*)
  | original : V → LiftVertex V E
  | left : E → LiftVertex V E
  | right : E → LiftVertex V E
  deriving DecidableEq, Fintype

def colour : LiftVertex V E → Fin 3
  | .original _ => 0
  | .left _ => 1
  | .right _ => 2

def liftFirst (u v : E → V) (q : E × Fin 3) : LiftVertex V E :=
  if q.2 = 0 then .original (u q.1)
  else if q.2 = 1 then .left q.1 else .right q.1

def liftSecond (u v : E → V) (q : E × Fin 3) : LiftVertex V E :=
  if q.2 = 0 then .left q.1
  else if q.2 = 1 then .right q.1 else .original (v q.1)

def extendCut (u v : E → V) (x : V → Bool) : LiftVertex V E → Bool
  | .original a => x a
  | .left e => !(x (u e))
  | .right e => !(x (v e))

def liftedModel (u v : E → V) : PairModel (LiftVertex V E) (E × Fin 3) :=
  labelledModel (liftFirst u v) (liftSecond u v) (fun _ => 1) colour

def liftCutValue (u v : E → V) (x : LiftVertex V E → Bool) : ℚ :=
  ∑ e, (cutBit (x (.original (u e))) (x (.left e)) +
    cutBit (x (.left e)) (x (.right e)) +
    cutBit (x (.right e)) (x (.original (v e))))

end Defs

section Selection
open scoped BigOperators

theorem cutBit_nonneg (a b : Bool) : 0 ≤ cutBit a b := by
  cases a <;> cases b <;> norm_num [cutBit]

theorem cutBit_le_one (a b : Bool) : cutBit a b ≤ 1 := by
  cases a <;> cases b <;> norm_num [cutBit]

theorem length_bound (p : List Move) : p.length ≤ (consumed p).1 + (consumed p).2 := by
  induction p with
  | nil => simp [consumed]
  | cons d p ih => cases d <;> simp only [consumed, List.length_cons] <;> omega

/-- All literal profile alignments, with no gap-gap column, are enumerated. -/
theorem legal_words (p : List Move) :
    Legal p ↔ p = [.D] ∨ p = [.H, .V] ∨ p = [.V, .H] := by
  constructor
  · intro hp
    change consumed p = (1, 1) at hp
    have hl : p.length ≤ 2 := by simpa [hp] using length_bound p
    cases p with
    | nil => simp [consumed] at hp
    | cons a p =>
        cases p with
        | nil => cases a <;> simp_all [consumed]
        | cons b p =>
            cases p with
            | nil => cases a <;> cases b <;> simp_all [consumed]
            | cons c p => simp only [List.length_cons] at hl; omega
  · rintro (rfl | rfl | rfl) <;> rfl

variable {V E : Type*} [Fintype E]

theorem diagonal_cost (M : PairModel V E) (x : V → Bool) :
    literalCost M x [.D] = baseline M := by
  simp [literalCost, baseline, firstTime]

private theorem separated_pair (c g w : ℚ) (a b : Bool) :
    w * (if firstTime a [.H, .V] = firstTime b [.H, .V] then c else 2*g) =
      w*c - w*(c-2*g)*cutBit a b := by
  cases a <;> cases b <;> simp [firstTime, cutBit] <;> ring

theorem separated_cost (M : PairModel V E) (x : V → Bool) :
    literalCost M x [.H, .V] = baseline M - cutGain M x ∧
    literalCost M x [.V, .H] = baseline M - cutGain M x := by
  constructor
  · unfold literalCost baseline cutGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    exact separated_pair _ _ _ _ _
  · unfold literalCost baseline cutGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases h₁ : x (M.first e) <;> cases h₂ : x (M.second e) <;>
      simp [firstTime, cutBit] <;> ring

/-- This is an attained minimum over every literal profile alignment. -/
theorem splitCost_exact (M : PairModel V E) (x : V → Bool) :
    (∀ p, Legal p → splitCost M x ≤ literalCost M x p) ∧
    (∃ p, Legal p ∧ literalCost M x p = splitCost M x) := by
  constructor
  · intro p hp
    rcases (legal_words p).mp hp with rfl | rfl | rfl
    · rw [diagonal_cost]; exact min_le_left _ _
    · rw [(separated_cost M x).1]; exact min_le_right _ _
    · rw [(separated_cost M x).2]; exact min_le_right _ _
  · by_cases h : baseline M ≤ baseline M - cutGain M x
    · exact ⟨[.D], rfl, by rw [diagonal_cost, splitCost, min_eq_left h]⟩
    · exact ⟨[.H, .V], rfl, by
        rw [(separated_cost M x).1, splitCost, min_eq_right (le_of_not_ge h)]⟩

theorem splitCost_formula (M : PairModel V E) (x : V → Bool) :
    splitCost M x = baseline M - max 0 (cutGain M x) := by
  unfold splitCost
  by_cases h : 0 ≤ cutGain M x
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left (le_of_not_ge h), min_eq_left (by linarith)]
    ring

/-- Any positive improvement forces a proper bipartition. -/
theorem positive_gain_proper (M : PairModel V E) (x : V → Bool)
    (h : 0 < cutGain M x) : Proper x := by
  by_contra hp
  have heq : ∀ a b, x a = x b := by
    intro a b
    by_contra hn
    exact hp ⟨a, b, hn⟩
  have hz : cutGain M x = 0 := by
    unfold cutGain
    apply Finset.sum_eq_zero
    intro e _
    simp [cutBit, heq (M.first e) (M.second e)]
  linarith

/-- Positive one-step improvements are exactly positive weighted cuts, with a
proper split and a literal legal profile path in the alignment-side statement. -/
theorem positive_threshold (M : PairModel V E) (k : ℚ) (hk : 0 < k) :
    (∃ x : V → Bool, k ≤ cutGain M x) ↔
    (∃ x : V → Bool, Proper x ∧ ∃ p, Legal p ∧
      literalCost M x p ≤ baseline M - k) := by
  constructor
  · rintro ⟨x, hx⟩
    have hpos : 0 < cutGain M x := lt_of_lt_of_le hk hx
    obtain ⟨p, hp, heq⟩ := (splitCost_exact M x).2
    refine ⟨x, positive_gain_proper M x hpos, p, hp, ?_⟩
    rw [heq, splitCost_formula, max_eq_right hpos.le]
    linarith
  · rintro ⟨x, _, p, hp, hc⟩
    refine ⟨x, ?_⟩
    have hb := (splitCost_exact M x).1 p hp
    rw [splitCost_formula] at hb
    by_cases hg : 0 ≤ cutGain M x
    · rw [max_eq_right hg] at hb
      linarith
    · rw [max_eq_left (le_of_not_ge hg)] at hb
      linarith

/-- With a genuine metric through the gap, the initial column is already optimal. -/
theorem gap_triangle_no_improvement (M : PairModel V E) (x : V → Bool)
    (hw : ∀ e, 0 ≤ M.weight e)
    (htriangle : ∀ e, 0 < M.weight e → M.substitution e ≤ 2 * M.gap) :
    splitCost M x = baseline M := by
  have hg : cutGain M x ≤ 0 := by
    apply Finset.sum_nonpos
    intro e _
    by_cases hz : M.weight e = 0
    · simp [hz]
    have hp : 0 < M.weight e := lt_of_le_of_ne (hw e) (Ne.symm hz)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hw e) (sub_nonpos.mpr (htriangle e hp)))
      (cutBit_nonneg _ _)
  rw [splitCost_formula, max_eq_left hg, sub_zero]

/-- For two residue types, fixed mismatch3/gap1 scoring has an exact optimum:
separate the letters. Arbitrary nonnegative pair weights are allowed. -/
theorem binary_gain_optimal (u v : E → V) (w : E → ℚ) (label x : V → Bool)
    (hw : ∀ e, 0 ≤ w e) :
    cutGain (labelledModel u v w label) x ≤
      cutGain (labelledModel u v w label) label := by
  unfold cutGain
  apply Finset.sum_le_sum
  intro e _
  have h := hw e
  cases h₁ : label (u e) <;> cases h₂ : label (v e) <;>
    cases h₃ : x (u e) <;> cases h₄ : x (v e) <;>
    simp [labelledModel, uniformCost, cutBit, h₁, h₂, h₃, h₄] <;> linarith

theorem binary_split_optimal (u v : E → V) (w : E → ℚ) (label x : V → Bool)
    (hw : ∀ e, 0 ≤ w e) :
    splitCost (labelledModel u v w label) label ≤
      splitCost (labelledModel u v w label) x := by
  rw [splitCost_formula, splitCost_formula]
  exact sub_le_sub_left (max_le_max_left 0 (binary_gain_optimal u v w label x hw)) _

/-- A legal proper split attains the binary optimum even for monochromatic
input: in that case any proper split realigns diagonally at the original cost. -/
theorem binary_proper_optimum [Nontrivial V]
    (u v : E → V) (w : E → ℚ) (label : V → Bool) (hw : ∀ e, 0 ≤ w e) :
    ∃ x : V → Bool, Proper x ∧
      ∀ y : V → Bool, splitCost (labelledModel u v w label) x ≤
        splitCost (labelledModel u v w label) y := by
  classical
  by_cases hp : Proper label
  · exact ⟨label, hp, fun y => binary_split_optimal u v w label y hw⟩
  · have heq : ∀ a b, label a = label b := by
      intro a b
      by_contra hn
      exact hp ⟨a, b, hn⟩
    have htriangle : ∀ e, (labelledModel u v w label).substitution e ≤
        2 * (labelledModel u v w label).gap := by
      intro e
      norm_num [labelledModel, uniformCost, heq (u e) (v e)]
    have hall : ∀ y, splitCost (labelledModel u v w label) y =
        baseline (labelledModel u v w label) := fun y =>
      gap_triangle_no_improvement _ y hw (fun e _ => htriangle e)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    let x : V → Bool := fun z => decide (z = a)
    refine ⟨x, ⟨a, b, ?_⟩, ?_⟩
    · simp [x, Ne.symm hab]
    · intro y
      rw [hall, hall]

end Selection

section Reduction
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

end Reduction

section Metric
open scoped BigOperators

/-- A variable residue alphabet with off-diagonal distances two or three. -/
def graphMetric {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a b : V) : ℚ :=
  if a = b then 0 else 2 + if adj a b then 1 else 0

theorem graphMetric_self {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a : V) :
    graphMetric adj a a = 0 := by simp [graphMetric]

theorem graphMetric_positive {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) {a b : V} (h : a ≠ b) : 0 < graphMetric adj a b := by
  cases ha : adj a b <;> norm_num [graphMetric, h, ha]

theorem graphMetric_symmetric {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (hs : ∀ a b, adj a b = adj b a) (a b : V) :
    graphMetric adj a b = graphMetric adj b a := by
  by_cases h : a = b
  · subst b
    simp [graphMetric]
  · simp [graphMetric, h, Ne.symm h, hs a b]

theorem graphMetric_triangle {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (a b c : V) :
    graphMetric adj a c ≤ graphMetric adj a b + graphMetric adj b c := by
  by_cases hab : a = b
  · subst b; simp [graphMetric]
  by_cases hbc : b = c
  · subst c; simp [graphMetric]
  by_cases hac : a = c
  · subst c
    cases h₁ : adj a b <;> cases h₂ : adj b a <;>
      norm_num [graphMetric, hab, Ne.symm hab, h₁, h₂]
  · cases h₁ : adj a b <;> cases h₂ : adj b c <;> cases h₃ : adj a c <;>
      norm_num [graphMetric, hab, hbc, hac, h₁, h₂, h₃]

/-- Unweighted SP over all unordered pairs: the full square indexing gives zero
weight to the diagonal and lower triangle solely to count each pair once. -/
def metricModel (n : ℕ) (adj : Fin n → Fin n → Bool) :
    PairModel (Fin n) (Fin n × Fin n) :=
  ⟨Prod.fst, Prod.snd, fun p => if p.1 < p.2 then 1 else 0,
    fun p => graphMetric adj p.1 p.2, 1⟩

def graphCut (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) : ℚ :=
  ∑ p : Fin n × Fin n,
    if p.1 < p.2 then (if adj p.1 p.2 then cutBit (x p.1) (x p.2) else 0) else 0

/-- Every simple graph is encoded by an unweighted one-column SP instance with
a residue metric in {0,2,3}, positive gap cost one, and one residue per vertex. -/
theorem metric_gain (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) :
    cutGain (metricModel n adj) x = graphCut n adj x := by
  unfold cutGain graphCut
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 < p.2
  · have hn : p.1 ≠ p.2 := ne_of_lt h
    cases ha : adj p.1 p.2 <;> simp [metricModel, graphMetric, h, hn, ha]
  · simp [metricModel, h]

theorem metric_threshold (n : ℕ) (adj : Fin n → Fin n → Bool)
    (k : ℚ) (hk : 0 < k) :
    (∃ x : Fin n → Bool, k ≤ graphCut n adj x) ↔
    (∃ x : Fin n → Bool, Proper x ∧ ∃ p, Legal p ∧
      literalCost (metricModel n adj) x p ≤ baseline (metricModel n adj) - k) := by
  simpa only [metric_gain] using positive_threshold (metricModel n adj) k hk

end Metric

section Guarded
open scoped BigOperators

def allowed (p : List Move) : Prop :=
  p.IsChain (fun a b => ¬(a = .H ∧ b = .V) ∧ ¬(a = .V ∧ b = .H))

def GuardLegal (p : List Move) : Prop := consumed p = (2, 2) ∧ allowed p

/-- First three residues are the data alphabet; residue3 is the common guard. -/
def guardDistance (a b : Fin 4) : ℚ :=
  if a = b then 0 else if a = 3 ∨ b = 3 then 3 else 6

def guardInitial (a b : Fin 3) : ℚ := if a = b then 0 else 6

def residueAt (a : Fin 3) (i : ℕ) : Fin 4 := if i = 0 then a.castSucc else 3

def emit (a : Fin 3) (side : Bool) (i j : ℕ) : Move → Option (Fin 4)
  | .H => if side then some (residueAt a i) else none
  | .V => if side then none else some (residueAt a j)
  | .D => some (residueAt a (if side then i else j))

def emittedCost : Option (Fin 4) → Option (Fin 4) → ℚ
  | none, none => 0
  | some a, some b => guardDistance a b
  | _, _ => 1

/-- Literal two-row SP parser. Every move advances the appropriate profile
index, and a residue-gap column costs one. -/
def guardPairCost (a b : Fin 3) (sa sb : Bool) (i j : ℕ) : List Move → ℚ
  | [] => 0
  | d :: p => emittedCost (emit a sa i j d) (emit b sb i j d) +
      match d with
      | .H => guardPairCost a b sa sb (i + 1) j p
      | .V => guardPairCost a b sa sb i (j + 1) p
      | .D => guardPairCost a b sa sb (i + 1) (j + 1) p

variable {V E : Type*} [Fintype E]

def guardCost (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) (p : List Move) : ℚ :=
  ∑ e, w e * guardPairCost (label (u e)) (label (v e)) (x (u e)) (x (v e)) 0 0 p

def guardBase (u v : E → V) (w : E → ℚ) (label : V → Fin 3) : ℚ :=
  ∑ e, w e * guardInitial (label (u e)) (label (v e))

def guardGain (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) : ℚ :=
  ∑ e, w e * (guardInitial (label (u e)) (label (v e)) - 5) *
    cutBit (x (u e)) (x (v e))

def guardBest (u v : E → V) (w : E → ℚ) (label : V → Fin 3) (x : V → Bool) : ℚ :=
  min (guardBase u v w label) (guardBase u v w label - guardGain u v w label x)

/-- All four metric axioms are checked over the fixed four-residue alphabet. -/
theorem guard_metric :
    (∀ a : Fin 4, guardDistance a a = 0) ∧
    (∀ a b : Fin 4, a ≠ b → 0 < guardDistance a b) ∧
    (∀ a b : Fin 4, guardDistance a b = guardDistance b a) ∧
    (∀ a b c : Fin 4, guardDistance a c ≤ guardDistance a b + guardDistance b c) := by decide +kernel

/-- Complete enumeration for two profile columns with opposite adjacent gaps forbidden. -/
theorem guard_legal_words (p : List Move) :
    GuardLegal p ↔ p = [.D, .D] ∨ p = [.H, .D, .V] ∨ p = [.V, .D, .H] := by
  constructor
  · rintro ⟨hc, ha⟩
    have hl : p.length ≤ 4 := by simpa [hc] using length_bound p
    cases p with
    | nil => simp [consumed] at hc
    | cons a p =>
        cases p with
        | nil => cases a <;> simp [consumed] at hc
        | cons b p =>
            cases p with
            | nil => cases a <;> cases b <;> simp_all [consumed, allowed]
            | cons c p =>
                cases p with
                | nil => cases a <;> cases b <;> cases c <;> simp_all [consumed, allowed]
                | cons d p =>
                    cases p with
                    | nil => cases a <;> cases b <;> cases c <;> cases d <;>
                        simp_all [consumed, allowed]
                    | cons e p => simp only [List.length_cons] at hl; omega
  · rintro (rfl | rfl | rfl) <;> simp [GuardLegal, consumed, allowed]

/-- Exhaustive literal evaluation of every data-letter pair and side assignment. -/
theorem guard_pair_values : ∀ a b : Fin 3, ∀ sa sb : Bool,
    guardPairCost a b sa sb 0 0 [.D, .D] = guardInitial a b ∧
    guardPairCost a b sa sb 0 0 [.H, .D, .V] =
      guardInitial a b - (guardInitial a b - 5) * cutBit sa sb ∧
    guardPairCost a b sa sb 0 0 [.V, .D, .H] =
      guardInitial a b - (guardInitial a b - 5) * cutBit sa sb := by decide +kernel

theorem guard_path_costs (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) :
    guardCost u v w label x [.D, .D] = guardBase u v w label ∧
    guardCost u v w label x [.H, .D, .V] = guardBase u v w label - guardGain u v w label x ∧
    guardCost u v w label x [.V, .D, .H] = guardBase u v w label - guardGain u v w label x := by
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro e _
    rw [(guard_pair_values _ _ _ _).1]
  · unfold guardCost guardBase guardGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [(guard_pair_values _ _ _ _).2.1]
    ring
  · unfold guardCost guardBase guardGain
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [(guard_pair_values _ _ _ _).2.2]
    ring

theorem guardBest_exact (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) :
    (∀ p, GuardLegal p → guardBest u v w label x ≤ guardCost u v w label x p) ∧
    (∃ p, GuardLegal p ∧ guardCost u v w label x p = guardBest u v w label x) := by
  have hc := guard_path_costs u v w label x
  constructor
  · intro p hp
    rcases (guard_legal_words p).mp hp with rfl | rfl | rfl
    · rw [hc.1]; exact min_le_left _ _
    · rw [hc.2.1]; exact min_le_right _ _
    · rw [hc.2.2]; exact min_le_right _ _
  · by_cases h : guardBase u v w label ≤ guardBase u v w label - guardGain u v w label x
    · refine ⟨[.D, .D], by simp [GuardLegal, consumed, allowed], ?_⟩
      rw [hc.1, guardBest, min_eq_left h]
    · refine ⟨[.H, .D, .V], by simp [GuardLegal, consumed, allowed], ?_⟩
      rw [hc.2.1, guardBest, min_eq_right (le_of_not_ge h)]

theorem guarded_lift_baseline (u v : E → V) :
    guardBase (liftFirst u v) (liftSecond u v) (fun _ => 1) colour = 18 * Fintype.card E := by
  simp [guardBase, guardInitial, lifted_colours, Fintype.card_prod] <;> ring

theorem guarded_lift_gain (u v : E → V) (x : LiftVertex V E → Bool) :
    guardGain (liftFirst u v) (liftSecond u v) (fun _ => 1) colour x = liftCutValue u v x := by
  unfold guardGain
  simp only [guardInitial, lifted_colours, ↓reduceIte, one_mul]
  norm_num only
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, liftFirst, liftSecond, liftCutValue]

theorem guarded_lift_best (u v : E → V) (x : LiftVertex V E → Bool) :
    guardBest (liftFirst u v) (liftSecond u v) (fun _ => 1) colour x =
      18 * Fintype.card E - liftCutValue u v x := by
  have hn : 0 ≤ liftCutValue u v x := by
    apply Finset.sum_nonneg
    intro e _
    exact add_nonneg (add_nonneg (cutBit_nonneg _ _) (cutBit_nonneg _ _)) (cutBit_nonneg _ _)
  unfold guardBest
  rw [guarded_lift_baseline, guarded_lift_gain, min_eq_right (by linarith)]

/-- Fixed four-letter, two-column hardness without adjacent opposite gaps. -/
theorem guarded_alignment_threshold [Nonempty E] (u v : E → V) (k : ℚ) :
    (∃ x : V → Bool, k ≤ cutValue u v x) ↔
    (∃ y : LiftVertex V E → Bool, Proper y ∧ ∃ p, GuardLegal p ∧
      guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y p ≤
        16 * Fintype.card E - k) := by
  rw [cut_threshold u v k]
  constructor
  · rintro ⟨y, hy, hcut⟩
    obtain ⟨p, hp, heq⟩ := (guardBest_exact (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y).2
    refine ⟨y, hy, p, hp, ?_⟩
    rw [heq, guarded_lift_best]
    linarith
  · rintro ⟨y, hy, p, hp, hcost⟩
    refine ⟨y, hy, ?_⟩
    have hb := (guardBest_exact (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y).1 p hp
    rw [guarded_lift_best] at hb
    linarith

theorem guarded_optimum_transfer [Nonempty E] (u v : E → V) (x : V → Bool)
    (hx : ∀ z : V → Bool, cutValue u v z ≤ cutValue u v x) :
    Proper (extendCut u v x) ∧
    guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour
        (extendCut u v x) [.H, .D, .V] = 16 * Fintype.card E - cutValue u v x ∧
    ∀ y : LiftVertex V E → Bool, Proper y → ∀ p, GuardLegal p →
      16 * Fintype.card E - cutValue u v x ≤
        guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y p := by
  refine ⟨extension_proper u v x, ?_, ?_⟩
  · rw [(guard_path_costs _ _ _ _ _).2.1, guarded_lift_baseline, guarded_lift_gain, lift_attained]
    ring
  · intro y _ p hp
    have hb := (guardBest_exact (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y).1 p hp
    rw [guarded_lift_best] at hb
    have hl := lift_bound u v y
    have hm := hx (fun a => y (.original a))
    linarith

end Guarded

section UnweightedGuard
open scoped BigOperators

def dataDistance {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a b : V) : ℚ :=
  if a = b then 0 else 5 + if adj a b then 1 else 0

/-- None is the common guard; a data residue is some a. -/
def extendedDistance {V : Type*} [DecidableEq V] (adj : V → V → Bool) :
    Option V → Option V → ℚ
  | none, none => 0
  | some a, some b => dataDistance adj a b
  | _, _ => 3

private theorem data_bounds {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (a b : V) : 0 ≤ dataDistance adj a b ∧ dataDistance adj a b ≤ 6 := by
  by_cases h : a = b
  · simp [dataDistance, h]
  · cases ha : adj a b <;> norm_num [dataDistance, h, ha]

private theorem data_triangle {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (a b c : V) : dataDistance adj a c ≤ dataDistance adj a b + dataDistance adj b c := by
  by_cases hab : a = b
  · subst b; simp [dataDistance]
  by_cases hbc : b = c
  · subst c; simp [dataDistance]
  by_cases hac : a = c
  · subst c
    cases h₁ : adj a b <;> cases h₂ : adj b a <;>
      norm_num [dataDistance, hab, Ne.symm hab, h₁, h₂]
  · cases h₁ : adj a b <;> cases h₂ : adj b c <;> cases h₃ : adj a c <;>
      norm_num [dataDistance, hab, hbc, hac, h₁, h₂, h₃]

/-- The growing alphabet, including its guard, has a genuine residue metric.
Data distances are5/6; every guard--data distance is3. -/
theorem extended_metric {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (hs : ∀ a b, adj a b = adj b a) :
    (∀ a : Option V, extendedDistance adj a a = 0) ∧
    (∀ a b : Option V, a ≠ b → 0 < extendedDistance adj a b) ∧
    (∀ a b : Option V, extendedDistance adj a b = extendedDistance adj b a) ∧
    (∀ a b c : Option V, extendedDistance adj a c ≤
      extendedDistance adj a b + extendedDistance adj b c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    cases a <;> simp [extendedDistance, dataDistance]
  · intro a b h
    cases a with
    | none => cases b <;> simp_all [extendedDistance]
    | some a =>
        cases b with
        | none => norm_num [extendedDistance]
        | some b =>
            have hab : a ≠ b := by intro heq; exact h (congrArg some heq)
            cases ha : adj a b <;> norm_num [extendedDistance, dataDistance, hab, ha]
  · intro a b
    cases a with
    | none => cases b <;> rfl
    | some a =>
        cases b with
        | none => rfl
        | some b =>
            by_cases h : a = b
            · subst b
              simp [extendedDistance, dataDistance]
            · simp [extendedDistance, dataDistance, h, Ne.symm h, hs a b]
  · intro a b c
    cases a with
    | none =>
        cases b with
        | none => cases c <;> norm_num [extendedDistance]
        | some b =>
            cases c with
            | none => norm_num [extendedDistance]
            | some c =>
                have h := (data_bounds adj b c).1
                simp only [extendedDistance]
                linarith
    | some a =>
        cases b with
        | none =>
            cases c with
            | none => norm_num [extendedDistance]
            | some c =>
                have h := (data_bounds adj a c).2
                simp only [extendedDistance]
                linarith
        | some b =>
            cases c with
            | none =>
                have h := (data_bounds adj a b).1
                simp only [extendedDistance]
                linarith
            | some c => exact data_triangle adj a b c

def genericAt {V : Type*} (a : V) (i : ℕ) : Option V := if i = 0 then some a else none

/-- Outer none is a gap; some none is the guard residue. -/
def genericEmit {V : Type*} (a : V) (side : Bool) (i j : ℕ) : Move → Option (Option V)
  | .H => if side then some (genericAt a i) else none
  | .V => if side then none else some (genericAt a j)
  | .D => some (genericAt a (if side then i else j))

def genericEmittedCost {V : Type*} [DecidableEq V] (adj : V → V → Bool) :
    Option (Option V) → Option (Option V) → ℚ
  | none, none => 0
  | some a, some b => extendedDistance adj a b
  | _, _ => 1

def genericPairCost {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (a b : V) (sa sb : Bool) (i j : ℕ) : List Move → ℚ
  | [] => 0
  | d :: p => genericEmittedCost adj (genericEmit a sa i j d) (genericEmit b sb i j d) +
      match d with
      | .H => genericPairCost adj a b sa sb (i+1) j p
      | .V => genericPairCost adj a b sa sb i (j+1) p
      | .D => genericPairCost adj a b sa sb (i+1) (j+1) p

/-- Raw symbolic evaluation for arbitrary data residues, not only finite examples. -/
theorem generic_pair_values {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (a b : V) (sa sb : Bool) :
    genericPairCost adj a b sa sb 0 0 [.D,.D] = dataDistance adj a b ∧
    genericPairCost adj a b sa sb 0 0 [.H,.D,.V] =
      dataDistance adj a b - (dataDistance adj a b - 5) * cutBit sa sb ∧
    genericPairCost adj a b sa sb 0 0 [.V,.D,.H] =
      dataDistance adj a b - (dataDistance adj a b - 5) * cutBit sa sb := by
  cases sa <;> cases sb <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [genericPairCost, genericEmittedCost, genericEmit, genericAt,
      extendedDistance, cutBit] <;> ring

/-- Algebraic auxiliary only: its effective two-gap cost5 equals the true
guarded crossing cost1+3+1. The actual model still has gap cost one. -/
def virtualGuardModel (n : ℕ) (adj : Fin n → Fin n → Bool) :
    PairModel (Fin n) (Fin n × Fin n) :=
  ⟨Prod.fst, Prod.snd, fun p => if p.1 < p.2 then 1 else 0,
    fun p => dataDistance adj p.1 p.2, 5/2⟩

def unweightedGuardCost (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin n → Bool) (p : List Move) : ℚ :=
  ∑ e : Fin n × Fin n, (if e.1 < e.2 then (1 : ℚ) else 0) *
    genericPairCost adj e.1 e.2 (x e.1) (x e.2) 0 0 p

theorem unweighted_guard_costs (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) :
    unweightedGuardCost n adj x [.D,.D] = literalCost (virtualGuardModel n adj) x [.D] ∧
    unweightedGuardCost n adj x [.H,.D,.V] = literalCost (virtualGuardModel n adj) x [.H,.V] ∧
    unweightedGuardCost n adj x [.V,.D,.H] = literalCost (virtualGuardModel n adj) x [.V,.H] := by
  refine ⟨?_, ?_, ?_⟩
  · unfold unweightedGuardCost literalCost
    apply Finset.sum_congr rfl
    intro e _
    rw [(generic_pair_values _ _ _ _ _).1]
    simp [virtualGuardModel, firstTime]
  · unfold unweightedGuardCost literalCost
    apply Finset.sum_congr rfl
    intro e _
    rw [(generic_pair_values _ _ _ _ _).2.1]
    cases h₁ : x e.1 <;> cases h₂ : x e.2 <;>
      simp [virtualGuardModel, firstTime, cutBit, h₁, h₂] <;> ring
  · unfold unweightedGuardCost literalCost
    apply Finset.sum_congr rfl
    intro e _
    rw [(generic_pair_values _ _ _ _ _).2.2]
    cases h₁ : x e.1 <;> cases h₂ : x e.2 <;>
      simp [virtualGuardModel, firstTime, cutBit, h₁, h₂] <;> ring

theorem unweighted_guard_gain (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) :
    cutGain (virtualGuardModel n adj) x = graphCut n adj x := by
  unfold cutGain graphCut
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e.1 < e.2
  · have hn : e.1 ≠ e.2 := ne_of_lt h
    cases ha : adj e.1 e.2 <;> norm_num [virtualGuardModel, dataDistance, h, hn, ha]
  · simp [virtualGuardModel, h]

theorem unweighted_guard_path_values (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin n → Bool) :
    unweightedGuardCost n adj x [.D,.D] = baseline (virtualGuardModel n adj) ∧
    unweightedGuardCost n adj x [.H,.D,.V] =
      baseline (virtualGuardModel n adj) - graphCut n adj x ∧
    unweightedGuardCost n adj x [.V,.D,.H] =
      baseline (virtualGuardModel n adj) - graphCut n adj x := by
  simpa only [diagonal_cost, (separated_cost (virtualGuardModel n adj) x).1,
    (separated_cost (virtualGuardModel n adj) x).2, unweighted_guard_gain] using
    unweighted_guard_costs n adj x

/-- Exact equality of all attainable fixed-split costs across the two encodings. -/
theorem unweighted_guard_transfer (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin n → Bool) (t : ℚ) :
    (∃ p, Legal p ∧ literalCost (virtualGuardModel n adj) x p ≤ t) ↔
    (∃ p, GuardLegal p ∧ unweightedGuardCost n adj x p ≤ t) := by
  have hc := unweighted_guard_costs n adj x
  constructor
  · rintro ⟨p, hp, hv⟩
    rcases (legal_words p).mp hp with rfl | rfl | rfl
    · exact ⟨[.D,.D], by simp [GuardLegal, consumed, allowed], by simpa only [hc.1] using hv⟩
    · exact ⟨[.H,.D,.V], by simp [GuardLegal, consumed, allowed], by simpa only [hc.2.1] using hv⟩
    · exact ⟨[.V,.D,.H], by simp [GuardLegal, consumed, allowed], by simpa only [hc.2.2] using hv⟩
  · rintro ⟨p, hp, hv⟩
    rcases (guard_legal_words p).mp hp with rfl | rfl | rfl
    · exact ⟨[.D], rfl, by simpa only [hc.1] using hv⟩
    · exact ⟨[.H,.V], rfl, by simpa only [hc.2.1] using hv⟩
    · exact ⟨[.V,.H], rfl, by simpa only [hc.2.2] using hv⟩

/-- Unweighted hardness without opposite adjacent gaps; the data alphabet and
its metric are input-dependent, while the true gap cost remains one. -/
theorem unweighted_guard_threshold (n : ℕ) (adj : Fin n → Fin n → Bool)
    (k : ℚ) (hk : 0 < k) :
    (∃ x : Fin n → Bool, k ≤ graphCut n adj x) ↔
    (∃ x : Fin n → Bool, Proper x ∧ ∃ p, GuardLegal p ∧
      unweightedGuardCost n adj x p ≤ baseline (virtualGuardModel n adj) - k) := by
  simpa only [unweighted_guard_gain, unweighted_guard_transfer] using
    positive_threshold (virtualGuardModel n adj) k hk

end UnweightedGuard

end BestSplitCutsChallenge
