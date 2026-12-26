import Mathlib

noncomputable section

open scoped Classical

namespace ShufflePOA

open scoped BigOperators

structure Model (d n : ℕ) where
  pred : Fin n → List (Fin n)
  topological : ∀ u v, u ∈ pred v → u.val < v.val
  score : Fin n → Fin d → ℤ
  openI : ℕ
  extendI : ℕ
  openD : ℕ
  extendD : ℕ

inductive Column (d n : ℕ) where
  | pair (a : Fin d) (v : Fin n)
  | ins (a : Fin d)
  | del (v : Fin n)

inductive Mode where
  | matchColumn
  | insertion
  | deletion
  deriving DecidableEq

variable {d n : ℕ}

def Column.letter : Column d n → Option (Fin d)
  | .pair a _ | .ins a => some a
  | .del _ => none

def Column.node : Column d n → Option (Fin n)
  | .pair _ v | .del v => some v
  | .ins _ => none

def Column.mode : Column d n → Mode
  | .pair _ _ => .matchColumn
  | .ins _ => .insertion
  | .del _ => .deletion

def contribution (g : Model d n) (previous : Mode) : Column d n → ℤ
  | .pair a v => g.score v a
  | .ins _ => -((if previous = .insertion then g.extendI else g.openI : ℕ) : ℤ)
  | .del _ => -((if previous = .deletion then g.extendD else g.openD : ℕ) : ℤ)

def alignmentScore (g : Model d n) (columns : List (Column d n)) : ℤ :=
  (columns.foldl
    (fun state column => (column.mode, state.2 + contribution g state.1 column))
    (.matchColumn, 0)).2

def adjacent {α : Type} (rel : α → α → Prop) (xs : List α) : Prop :=
  ∀ uv ∈ xs.zip (xs.drop 1), rel uv.1 uv.2

def IsLocalAlignment (g : Model d n) (x : List (Fin d))
    (columns : List (Column d n)) : Prop :=
  (∃ left right : List (Fin d),
    x = left ++ columns.filterMap Column.letter ++ right) ∧
  adjacent (fun u v => u ∈ g.pred v) (columns.filterMap Column.node)

def localScoreSet (g : Model d n) (x : List (Fin d)) : Set ℤ :=
  {s | s = 0 ∨ ∃ columns, IsLocalAlignment g x columns ∧ alignmentScore g columns = s}

structure Row (n : ℕ) where
  matchAt : Fin n → ℤ
  insAt : Fin n → ℤ

def zeroRow (n : ℕ) : Row n := ⟨fun _ => 0, fun _ => 0⟩

def max0 (xs : List ℤ) : ℤ := xs.foldl max 0

def deletion (g : Model d n) (r : Row n) : Fin n → ℤ :=
  (List.finRange n).foldl (fun known v =>
    Function.update known v (max0 ((g.pred v).flatMap fun u =>
      [r.matchAt u - g.openD, r.insAt u - g.openD, known u - g.extendD]))) (fun _ => 0)

def advance (g : Model d n) (r : Row n) (a : Fin d) : Row n :=
  let del := deletion g r
  ⟨fun v => max 0 (g.score v a + max0 ((g.pred v).flatMap fun u =>
     [r.matchAt u, r.insAt u, del u])),
   fun v => max0 [r.matchAt v - g.openI, del v - g.openI, r.insAt v - g.extendI]⟩

def rowBest (g : Model d n) (r : Row n) : ℤ :=
  let del := deletion g r
  max0 ((List.finRange n).flatMap fun v => [r.matchAt v, r.insAt v, del v])

def scan (g : Model d n) (x : List (Fin d)) (start : Row n) : Row n × ℤ :=
  x.foldl (fun state a =>
    let next := advance g state.1 a
    (next, max state.2 (rowBest g next))) (start, 0)

def localScore (g : Model d n) (x : List (Fin d)) : ℤ :=
  (scan g x (zeroRow n)).2

def Counts (d : ℕ) := Fin d → ℕ

def counts (x : List (Fin d)) : Counts d := fun a => x.count a

def countTotal (b : Counts d) : ℕ := ∑ a, b a

def completions (b : Counts d) : ℕ := (countTotal b).factorial / ∏ a, (b a).factorial

def words (d : ℕ) : ℕ → List (List (Fin d))
  | 0 => [[]]
  | k + 1 => (List.finRange d).flatMap fun a => (words d k).map fun x => a :: x

def orbit (b : Counts d) : List (List (Fin d)) :=
  (words d (countTotal b)).filter fun x => decide (counts x = b)

def subtractLetter (b : Counts d) (a : Fin d) : Counts d :=
  Function.update b a (b a - 1)

def countFuture (g : Model d n) (t : ℤ) : ℕ → Counts d → Row n → ℕ
  | 0, _, _ => 0
  | k + 1, b, r => ∑ a : Fin d,
      if b a = 0 then 0 else
        let b' := subtractLetter b a
        let r' := advance g r a
        if t ≤ rowBest g r' then completions b' else countFuture g t k b' r'

def hitCount (g : Model d n) (b : Counts d) (t : ℤ) : ℕ :=
  if t ≤ 0 then completions b else countFuture g t (countTotal b) b (zeroRow n)

def nodeCap (g : Model d n) (b : Counts d) (v : Fin n) : ℤ :=
  max0 (((List.finRange d).filter fun a => decide (b a > 0)).map (g.score v))

def letterCap (g : Model d n) (b : Counts d) : ℤ :=
  ∑ a : Fin d, (b a : ℤ) * max0 ((List.finRange n).map fun v => g.score v a)

def laterGain (g : Model d n) (b : Counts d) : Fin n → ℤ :=
  (List.finRange n).reverse.foldl (fun known w =>
    (g.pred w).foldl (fun next u => Function.update next u
      (max (next u) (nodeCap g b w + known w))) known) (fun _ => 0)

def suffixCeiling (g : Model d n) (b : Counts d) (r : Row n) : ℤ :=
  let c := letterCap g b
  let later := laterGain g b
  let del := deletion g r
  let fresh := min c (max0 ((List.finRange n).map fun v => nodeCap g b v + later v))
  max fresh (max0 ((List.finRange n).map fun v =>
    max (r.matchAt v) (max (r.insAt v) (del v)) + min c (later v)))

noncomputable def tailFraction (g : Model d n) (b : Counts d) (t : ℤ) : ℚ :=
  (hitCount g b t : ℚ) / (completions b : ℚ)

def adjustedOptimum (g : Model d n) (x : List (Fin d)) (threshold : ℤ) : ℤ :=
  max 0 (localScore g x - threshold + 1)

def occursAsNeighbors (x : List (Fin d)) (u v : Fin d) : Prop :=
  ∃ left right : List (Fin d), x = left ++ [u, v] ++ right

end ShufflePOA
