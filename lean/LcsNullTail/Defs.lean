module
public import Mathlib
public noncomputable section
namespace LcsNullTail

abbrev Word := List ℕ

def words (q : ℕ) : ℕ → List Word
  | 0 => [[]]
  | n+1 => (words q n).flatMap fun x => (List.range q).map fun a => x ++ [a]

def common (x y : Word) (l : ℕ) : Prop :=
  ∃ w : Word, w.length = l ∧ w.Sublist x ∧ w.Sublist y

def tailCount (q n d : ℕ) : ℕ := by
  classical
  exact ((words q n).flatMap fun x =>
    (words q n).filter fun y => decide (common x y (n-d))).length

def lessCount (q n N l : ℕ) : ℕ := by
  classical
  exact ((words q n).flatMap fun x =>
    (words q N).filter fun y => decide (¬common x y l)).length

/-- Unmatched suffixes of the distinct length-l subsequences of x. -/
def patterns (x : Word) (l : ℕ) : List Word :=
  (x.sublists.filter (fun w => w.length == l)).eraseDups

def consume (a : ℕ) : Word → Word
  | [] => []
  | b :: w => if a = b then w else b :: w

def survival (q : ℕ) (R : List Word) : ℕ → ℕ
  | 0 => if [] ∈ R then 0 else 1
  | k+1 => if [] ∈ R then 0 else
      ((List.range q).map fun a => survival q (R.map (consume a)) k).sum

/-- Banded, capped insertion-deletion distance using fuel equal to i+j. -/
def grid (d : ℕ) (x y : Word) : ℕ → ℕ → ℕ → ℕ
  | _, 0, j => if j ≤ d then j else 2*d+1
  | _, i+1, 0 => if i+1 ≤ d then i+1 else 2*d+1
  | 0, _+1, _+1 => 2*d+1
  | f+1, i+1, j+1 =>
    if d < i-j ∨ d < j-i then 2*d+1 else
    min (2*d+1) (min (1 + min (grid d x y f i (j+1)) (grid d x y f (i+1) j))
      (if x[i]? = y[j]? then grid d x y f i j else 2*d+1))

structure State where
  x : Word
  y : Word
  row : List ℕ
  col : List ℕ
deriving DecidableEq, Inhabited

def start : State := ⟨[], [], [0], [0]⟩

def names (letters : Word) : Word :=
  letters.foldl (fun seen c => if c ∈ seen then seen else seen ++ [c]) []

def lastLetters (d : ℕ) (w : Word) := w.drop (w.length-d)

def arm (d width : ℕ) (old history : List ℕ) (a : ℕ) : List ℕ :=
  let inf := 2*d+1
  (List.range width).reverse.foldl (fun suffix k =>
    let h := k+1
    let value := if history.length < h then h else
      let diag := if history.getD (history.length-h) inf = a then old.getD h inf else inf
      min inf (min diag (1 + min (old.getD (h-1) inf) (suffix.headD inf)))
    value :: suffix) []

def step (d : ℕ) (s : State) (a b : ℕ) : Option State :=
  let inf := 2*d+1
  let width := min d (s.x.length+1)
  let row := arm d width s.row s.y a
  let col := arm d width s.col s.x b
  let diag := min inf (min (if a = b then s.row.headD inf else inf)
    (1 + min (row.headD inf) (col.headD inf)))
  let x := lastLetters d (s.x ++ [a])
  let y := lastLetters d (s.y ++ [b])
  let labels := names (x ++ y)
  if diag > 2*d then none else
    some ⟨x.map (fun c => labels.idxOf c), y.map (fun c => labels.idxOf c), diag :: row, diag :: col⟩

structure Column where
  a : ℕ
  b : ℕ
  weight : ℕ
deriving DecidableEq

def columns (q t : ℕ) : List Column :=
  let named := (List.range t).flatMap fun a =>
    (List.range t).map fun b => Column.mk a b 1
  let fresh := if t < q then ((List.range t).flatMap (fun a =>
    [Column.mk a t (q-t), Column.mk t a (q-t)])) ++ [Column.mk t t (q-t)] else []
  named ++ fresh ++ (if t+1 < q then [Column.mk t (t+1) ((q-t)*(q-t-1))] else [])

def available (q : ℕ) (s : State) := columns q (names (s.x ++ s.y)).length

def paths (q d : ℕ) (s : State) : ℕ → ℕ
  | 0 => 1
  | n+1 => ((available q s).map fun c =>
      match step d s c.a c.b with
      | none => 0
      | some next => c.weight * paths q d next n).sum

def reachable (q d : ℕ) : Set State :=
  {s | Relation.ReflTransGen (fun u v : State =>
    ∃ c ∈ available q u, 0 < c.weight ∧ step d u c.a c.b = some v) start s}

def bell (n : ℕ) : ℕ := Nat.card {r : Fin n → Fin n → Prop // Equivalence r}

def denominator (q : ℕ) : Polynomial ℤ :=
  let z : Polynomial ℤ := Polynomial.X
  (1-Polynomial.C (q : ℤ)*z)^5 * (1-z)^5 * (1+z) * (1+z+z^2)^2

end LcsNullTail
