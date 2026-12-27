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
  sorry

theorem cutBit_le_one (a b : Bool) : cutBit a b ≤ 1 := by
  sorry

theorem length_bound (p : List Move) : p.length ≤ (consumed p).1 + (consumed p).2 := by
  sorry

/-- All literal profile alignments, with no gap-gap column, are enumerated. -/
theorem legal_words (p : List Move) :
    Legal p ↔ p = [.D] ∨ p = [.H, .V] ∨ p = [.V, .H] := by
  sorry

variable {V E : Type*} [Fintype E]

theorem diagonal_cost (M : PairModel V E) (x : V → Bool) :
    literalCost M x [.D] = baseline M := by
  sorry

theorem separated_cost (M : PairModel V E) (x : V → Bool) :
    literalCost M x [.H, .V] = baseline M - cutGain M x ∧
    literalCost M x [.V, .H] = baseline M - cutGain M x := by
  sorry

/-- This is an attained minimum over every literal profile alignment. -/
theorem splitCost_exact (M : PairModel V E) (x : V → Bool) :
    (∀ p, Legal p → splitCost M x ≤ literalCost M x p) ∧
    (∃ p, Legal p ∧ literalCost M x p = splitCost M x) := by
  sorry

theorem splitCost_formula (M : PairModel V E) (x : V → Bool) :
    splitCost M x = baseline M - max 0 (cutGain M x) := by
  sorry

/-- Any positive improvement forces a proper bipartition. -/
theorem positive_gain_proper (M : PairModel V E) (x : V → Bool)
    (h : 0 < cutGain M x) : Proper x := by
  sorry

/-- Positive one-step improvements are exactly positive weighted cuts, with a
proper split and a literal legal profile path in the alignment-side statement. -/
theorem positive_threshold (M : PairModel V E) (k : ℚ) (hk : 0 < k) :
    (∃ x : V → Bool, k ≤ cutGain M x) ↔
    (∃ x : V → Bool, Proper x ∧ ∃ p, Legal p ∧
      literalCost M x p ≤ baseline M - k) := by
  sorry

/-- With a genuine metric through the gap, the initial column is already optimal. -/
theorem gap_triangle_no_improvement (M : PairModel V E) (x : V → Bool)
    (hw : ∀ e, 0 ≤ M.weight e)
    (htriangle : ∀ e, 0 < M.weight e → M.substitution e ≤ 2 * M.gap) :
    splitCost M x = baseline M := by
  sorry

/-- For two residue types, fixed mismatch3/gap1 scoring has an exact optimum:
separate the letters. Arbitrary nonnegative pair weights are allowed. -/
theorem binary_gain_optimal (u v : E → V) (w : E → ℚ) (label x : V → Bool)
    (hw : ∀ e, 0 ≤ w e) :
    cutGain (labelledModel u v w label) x ≤
      cutGain (labelledModel u v w label) label := by
  sorry

theorem binary_split_optimal (u v : E → V) (w : E → ℚ) (label x : V → Bool)
    (hw : ∀ e, 0 ≤ w e) :
    splitCost (labelledModel u v w label) label ≤
      splitCost (labelledModel u v w label) x := by
  sorry

/-- A legal proper split attains the binary optimum even for monochromatic
input: in that case any proper split realigns diagonally at the original cost. -/
theorem binary_proper_optimum [Nontrivial V]
    (u v : E → V) (w : E → ℚ) (label : V → Bool) (hw : ∀ e, 0 ≤ w e) :
    ∃ x : V → Bool, Proper x ∧
      ∀ y : V → Bool, splitCost (labelledModel u v w label) x ≤
        splitCost (labelledModel u v w label) y := by
  sorry

end Selection

section Reduction
open scoped BigOperators

variable {V E : Type*} [Fintype E]

theorem cutValue_nonneg (u v : E → V) (x : V → Bool) : 0 ≤ cutValue u v x := by
  sorry

/-- Every original edge is replaced by a length-three path, with an exact
two-unit baseline and at most one additional unit for crossing endpoints. -/
theorem lift_bound (u v : E → V) (x : LiftVertex V E → Bool) :
    liftCutValue u v x ≤ 2 * Fintype.card E + cutValue u v (fun a => x (.original a)) := by
  sorry

/-- Every original cut has an explicitly constructed attaining extension. -/
theorem lift_attained (u v : E → V) (x : V → Bool) :
    liftCutValue u v (extendCut u v x) = 2 * Fintype.card E + cutValue u v x := by
  sorry

theorem extension_proper [Nonempty E] (u v : E → V) (x : V → Bool) :
    Proper (extendCut u v x) := by
  sorry

/-- An exact threshold reduction; no optimum-value oracle is assumed. -/
theorem cut_threshold [Nonempty E] (u v : E → V) (k : ℚ) :
    (∃ x : V → Bool, k ≤ cutValue u v x) ↔
    (∃ y : LiftVertex V E → Bool, Proper y ∧
      2 * Fintype.card E + k ≤ liftCutValue u v y) := by
  sorry

/-- All constructed pairs join different letters of a fixed three-letter alphabet. -/
theorem lifted_colours (u v : E → V) (q : E × Fin 3) :
    colour (liftFirst u v q) ≠ colour (liftSecond u v q) := by
  sorry

/-- The sparse SP construction has no self-pairs. -/
theorem lifted_no_loops (u v : E → V) (q : E × Fin 3) :
    liftFirst u v q ≠ liftSecond u v q := by
  sorry

/-- No unordered row pair is repeated.  Thus every nonzero SP weight is one. -/
theorem lifted_no_parallel (u v : E → V) (q r : E × Fin 3)
    (h : (liftFirst u v q = liftFirst u v r ∧ liftSecond u v q = liftSecond u v r) ∨
      (liftFirst u v q = liftSecond u v r ∧ liftSecond u v q = liftFirst u v r)) : q = r := by
  sorry

theorem lifted_baseline (u v : E → V) :
    baseline (liftedModel u v) = 9 * Fintype.card E := by
  sorry

/-- The cut gain is the ordinary unweighted cut of the tripartite graph. -/
theorem lifted_gain (u v : E → V) (x : LiftVertex V E → Bool) :
    cutGain (liftedModel u v) x = liftCutValue u v x := by
  sorry

theorem lifted_split_cost (u v : E → V) (x : LiftVertex V E → Bool) :
    splitCost (liftedModel u v) x = 9 * Fintype.card E - liftCutValue u v x := by
  sorry

/-- Literal alignment decision equivalence.  Each proper split has just three
possible profile alignments, yet choosing the split solves the input Max-Cut. -/
theorem alignment_threshold [Nonempty E] (u v : E → V) (k : ℚ) :
    (∃ x : V → Bool, k ≤ cutValue u v x) ↔
    (∃ y : LiftVertex V E → Bool, Proper y ∧
      ∃ p, Legal p ∧ literalCost (liftedModel u v) y p ≤ 7 * Fintype.card E - k) := by
  sorry

/-- An optimal original cut gives an explicitly attaining literal profile path,
with a lower bound against every proper split and every legal path. -/
theorem optimum_transfer [Nonempty E] (u v : E → V) (x : V → Bool)
    (hx : ∀ z : V → Bool, cutValue u v z ≤ cutValue u v x) :
    Proper (extendCut u v x) ∧
    literalCost (liftedModel u v) (extendCut u v x) [.H, .V] =
      7 * Fintype.card E - cutValue u v x ∧
    ∀ y : LiftVertex V E → Bool, Proper y → ∀ p, Legal p →
      7 * Fintype.card E - cutValue u v x ≤ literalCost (liftedModel u v) y p := by
  sorry

/-- Fixed mismatch3 scoring is a metric on the residue alphabet.  The gap cost
one is not compatible with the triangle inequality through the gap symbol. -/
theorem uniform_triangle {A : Type*} [DecidableEq A] (a b c : A) :
    uniformCost a c ≤ uniformCost a b + uniformCost b c := by
  sorry

end Reduction

section Metric
open scoped BigOperators

/-- A variable residue alphabet with off-diagonal distances two or three. -/
def graphMetric {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a b : V) : ℚ :=
  if a = b then 0 else 2 + if adj a b then 1 else 0

theorem graphMetric_self {V : Type*} [DecidableEq V] (adj : V → V → Bool) (a : V) :
    graphMetric adj a a = 0 := by
  sorry

theorem graphMetric_positive {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) {a b : V} (h : a ≠ b) : 0 < graphMetric adj a b := by
  sorry

theorem graphMetric_symmetric {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (hs : ∀ a b, adj a b = adj b a) (a b : V) :
    graphMetric adj a b = graphMetric adj b a := by
  sorry

theorem graphMetric_triangle {V : Type*} [DecidableEq V]
    (adj : V → V → Bool) (a b c : V) :
    graphMetric adj a c ≤ graphMetric adj a b + graphMetric adj b c := by
  sorry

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
  sorry

theorem metric_threshold (n : ℕ) (adj : Fin n → Fin n → Bool)
    (k : ℚ) (hk : 0 < k) :
    (∃ x : Fin n → Bool, k ≤ graphCut n adj x) ↔
    (∃ x : Fin n → Bool, Proper x ∧ ∃ p, Legal p ∧
      literalCost (metricModel n adj) x p ≤ baseline (metricModel n adj) - k) := by
  sorry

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
    (∀ a b c : Fin 4, guardDistance a c ≤ guardDistance a b + guardDistance b c) := by
  sorry

/-- Complete enumeration for two profile columns with opposite adjacent gaps forbidden. -/
theorem guard_legal_words (p : List Move) :
    GuardLegal p ↔ p = [.D, .D] ∨ p = [.H, .D, .V] ∨ p = [.V, .D, .H] := by
  sorry

/-- Exhaustive literal evaluation of every data-letter pair and side assignment. -/
theorem guard_pair_values : ∀ a b : Fin 3, ∀ sa sb : Bool,
    guardPairCost a b sa sb 0 0 [.D, .D] = guardInitial a b ∧
    guardPairCost a b sa sb 0 0 [.H, .D, .V] =
      guardInitial a b - (guardInitial a b - 5) * cutBit sa sb ∧
    guardPairCost a b sa sb 0 0 [.V, .D, .H] =
      guardInitial a b - (guardInitial a b - 5) * cutBit sa sb := by
  sorry

theorem guard_path_costs (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) :
    guardCost u v w label x [.D, .D] = guardBase u v w label ∧
    guardCost u v w label x [.H, .D, .V] = guardBase u v w label - guardGain u v w label x ∧
    guardCost u v w label x [.V, .D, .H] = guardBase u v w label - guardGain u v w label x := by
  sorry

theorem guardBest_exact (u v : E → V) (w : E → ℚ) (label : V → Fin 3)
    (x : V → Bool) :
    (∀ p, GuardLegal p → guardBest u v w label x ≤ guardCost u v w label x p) ∧
    (∃ p, GuardLegal p ∧ guardCost u v w label x p = guardBest u v w label x) := by
  sorry

theorem guarded_lift_baseline (u v : E → V) :
    guardBase (liftFirst u v) (liftSecond u v) (fun _ => 1) colour = 18 * Fintype.card E := by
  sorry

theorem guarded_lift_gain (u v : E → V) (x : LiftVertex V E → Bool) :
    guardGain (liftFirst u v) (liftSecond u v) (fun _ => 1) colour x = liftCutValue u v x := by
  sorry

theorem guarded_lift_best (u v : E → V) (x : LiftVertex V E → Bool) :
    guardBest (liftFirst u v) (liftSecond u v) (fun _ => 1) colour x =
      18 * Fintype.card E - liftCutValue u v x := by
  sorry

/-- Fixed four-letter, two-column hardness without adjacent opposite gaps. -/
theorem guarded_alignment_threshold [Nonempty E] (u v : E → V) (k : ℚ) :
    (∃ x : V → Bool, k ≤ cutValue u v x) ↔
    (∃ y : LiftVertex V E → Bool, Proper y ∧ ∃ p, GuardLegal p ∧
      guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y p ≤
        16 * Fintype.card E - k) := by
  sorry

theorem guarded_optimum_transfer [Nonempty E] (u v : E → V) (x : V → Bool)
    (hx : ∀ z : V → Bool, cutValue u v z ≤ cutValue u v x) :
    Proper (extendCut u v x) ∧
    guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour
        (extendCut u v x) [.H, .D, .V] = 16 * Fintype.card E - cutValue u v x ∧
    ∀ y : LiftVertex V E → Bool, Proper y → ∀ p, GuardLegal p →
      16 * Fintype.card E - cutValue u v x ≤
        guardCost (liftFirst u v) (liftSecond u v) (fun _ => 1) colour y p := by
  sorry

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

/-- The growing alphabet, including its guard, has a genuine residue metric.
Data distances are5/6; every guard--data distance is3. -/
theorem extended_metric {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (hs : ∀ a b, adj a b = adj b a) :
    (∀ a : Option V, extendedDistance adj a a = 0) ∧
    (∀ a b : Option V, a ≠ b → 0 < extendedDistance adj a b) ∧
    (∀ a b : Option V, extendedDistance adj a b = extendedDistance adj b a) ∧
    (∀ a b c : Option V, extendedDistance adj a c ≤
      extendedDistance adj a b + extendedDistance adj b c) := by
  sorry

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
  sorry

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
  sorry

theorem unweighted_guard_gain (n : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → Bool) :
    cutGain (virtualGuardModel n adj) x = graphCut n adj x := by
  sorry

theorem unweighted_guard_path_values (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin n → Bool) :
    unweightedGuardCost n adj x [.D,.D] = baseline (virtualGuardModel n adj) ∧
    unweightedGuardCost n adj x [.H,.D,.V] =
      baseline (virtualGuardModel n adj) - graphCut n adj x ∧
    unweightedGuardCost n adj x [.V,.D,.H] =
      baseline (virtualGuardModel n adj) - graphCut n adj x := by
  sorry

/-- Exact equality of all attainable fixed-split costs across the two encodings. -/
theorem unweighted_guard_transfer (n : ℕ) (adj : Fin n → Fin n → Bool)
    (x : Fin n → Bool) (t : ℚ) :
    (∃ p, Legal p ∧ literalCost (virtualGuardModel n adj) x p ≤ t) ↔
    (∃ p, GuardLegal p ∧ unweightedGuardCost n adj x p ≤ t) := by
  sorry

/-- Unweighted hardness without opposite adjacent gaps; the data alphabet and
its metric are input-dependent, while the true gap cost remains one. -/
theorem unweighted_guard_threshold (n : ℕ) (adj : Fin n → Fin n → Bool)
    (k : ℚ) (hk : 0 < k) :
    (∃ x : Fin n → Bool, k ≤ graphCut n adj x) ↔
    (∃ x : Fin n → Bool, Proper x ∧ ∃ p, GuardLegal p ∧
      unweightedGuardCost n adj x p ≤ baseline (virtualGuardModel n adj) - k) := by
  sorry

end UnweightedGuard

end BestSplitCutsChallenge
