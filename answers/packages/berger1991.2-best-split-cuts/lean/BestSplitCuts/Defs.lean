import Mathlib

/-! A literal one-column profile split and its weighted pairwise cost.
An indexed pair list permits sparse SP weights; repeated pairs would simply add
their weights.  The hard three-letter construction proves its pairs distinct. -/
namespace BestSplitCuts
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

end BestSplitCuts
