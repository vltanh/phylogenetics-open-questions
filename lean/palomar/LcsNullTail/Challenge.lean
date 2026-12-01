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

namespace LcsNullTailChallenge
open LcsNullTail Filter Topology
open scoped BigOperators

theorem finite_null_cdf (q n N l : ℕ) (hq : 0 < q) (hl : 1 ≤ l) (hn : l ≤ n) (hN : n ≤ N) :
    lessCount q n N l = ((words q n).map (fun x => survival q (patterns x l) N)).sum := by
  sorry

theorem band_exact (d : ℕ) (x y : Word) (hlen : x.length = y.length) :
    grid d x y (x.length + y.length) x.length y.length ≤ 2*d ↔
      common x y (x.length-d) := by
  sorry

theorem rejection_persists (d : ℕ) (x y : Word) (a b : ℕ) (hlen : x.length = y.length)
    (hneg : ¬common x y (x.length-d)) :
    ¬common (x ++ [a]) (y ++ [b]) (x.length+1-d) := by
  sorry

theorem orbit_counts (q n d : ℕ) (hq : 0 < q) :
    paths q d start n = tailCount q n d := by
  sorry

theorem state_bound (q d : ℕ) (hq : 0 < q) :
    (reachable q d).Finite ∧ (reachable q d).ncard ≤
      (d+1) * bell (2*d) * (2*d+2)^(2*d+1) := by
  sorry

theorem rational_series (q d : ℕ) (hq : 0 < q) :
    ∃ p r : Polynomial ℚ, r.coeff 0 = 1 ∧ ∀ n : ℕ,
      (∑ j ∈ Finset.range (n+1), r.coeff j * (tailCount q (n-j) d : ℚ)) = p.coeff n := by
  sorry

theorem radius_two_recurrence (q n : ℕ) (hq : 0 < q) :
    (∑ j ∈ Finset.range 16, (denominator q).coeff j * (tailCount q (n+15-j) 2 : ℤ)) = 0 := by
  sorry

theorem mean_ball_radius_two (q : ℕ) (hq : 2 ≤ q) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (tailCount q n 2 : ℝ) / (q : ℝ)^n -
      ((q : ℝ)-1)^4 / (4*(q : ℝ)^2) * (n : ℝ)^4)
    (fun n : ℕ => (n : ℝ)^3) := by
  sorry

theorem four_letter_example :
    tailCount 4 100 2 =
      195859727447538144369802042369446912501674578863790263665774628931852 := by
  sorry
end LcsNullTailChallenge
