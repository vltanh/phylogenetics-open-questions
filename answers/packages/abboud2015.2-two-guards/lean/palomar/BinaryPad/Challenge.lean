module
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
@[expose] public noncomputable section
namespace BinaryPad
open Finset
open scoped Classical

inductive Letter where
  | zero | one | left | right | mark | dot | flat | filler
  deriving DecidableEq

abbrev Word := List Letter

def repeatW (s : Word) (n : ℕ) : Word := (List.replicate n s).flatten

def run (n : ℕ) : Word := List.replicate n .zero ++ [.one]

def tape (a n : ℕ) := repeatW (run a) n

structure Frame (k : ℕ) where
  L : ℕ
  a : Fin k → ℕ
  v : Fin k → ℕ
  big : 0 < L
  prod : ∀ i, a i * v i = L
  cross : ∀ i j, i ≠ j → a i ∣ v j

def Tight {k : ℕ} (f : Frame k) := (∑ i, f.v i) = f.L + 1

def Room {k : ℕ} (f : Frame k) (x : Fin k → ℕ) :=
  ∃ z : Word, z.length = (∑ i, x i) ∧ ∀ i, z.Sublist (tape (f.a i) (x i))

open Letter
variable {k : ℕ}

def binary (a : Letter) : Bool := a == zero || a == one

def data (a : Letter) : Bool := a == mark || a == dot || a == flat

def Clean (w : Word) := ∀ c ∈ w, data c = true
def Bits (w : Word) := ∀ c ∈ w, binary c = true

def chunk (a D B : ℕ) (w : Word) :=
  List.replicate B left ++ (tape a D ++ w) ++ List.replicate B right

def row (a D B : ℕ) (l : List Word) := l.flatMap (chunk a D B)

def guarded (a D B P Q : ℕ) (l : List Word) :=
  tape a P ++ row a D B l ++ tape a Q

def thin (l : List Word) : Word := l.flatMap (fun w => left :: (w ++ [right]))

def fits (l : List Word) (w : Word) := ∃ v ∈ l, w.Sublist v

def tax (l : List Word) (w : Word) : ℕ := if fits l w then 1 else 2

def cost (all ws : List Word) := (ws.map (tax all)).sum

def mass (ws : List Word) := (ws.map List.length).sum

def Lonely (ls : Fin k → List Word) (e : ℕ) :=
  ∀ w, (∀ i, fits (ls i) w) → w.length ≤ e

def gap {k : ℕ} (i : Fin k) (D : ℕ) := if i.val = 0 then 0 else D

def instanceRow {k : ℕ} (f : Frame k) (D B T : ℕ) (ls : Fin k → List Word)
    (i : Fin k) :=
  guarded (f.a i) (gap i D) B (T*f.v i) (T*f.v i) (ls i)

def scoreBase {k : ℕ} (f : Frame k) (D B T N e : ℕ)
    (s : Fin k → ℕ) :=
  (∑ i, (T*f.v i + D*s i + T*f.v i)) + (2*B+e)*N

def wrap (B : ℕ) (w : Word) : Word :=
  List.replicate B left ++ w ++ List.replicate B right

def window (B m n : ℕ) (base w : Word) :=
  repeatW (wrap B base) m ++ wrap B w ++ repeatW (wrap B base) n

def copies {k : ℕ} (i : Fin k) (l : List Word) :=
  if i.val = 0 then l else l ++ l ++ l

def slack {k : ℕ} (N : ℕ) (i : Fin k) :=
  if i.val = 0 then 0 else N+N

def reserveSize {k : ℕ} (f : Frame k) (D N : ℕ) :=
  ∑ i, (f.a i-1) * (D * slack N i)

def cycleRows (ls : Fin k → List Word) : Fin k → List Word :=
  fun i => copies i (ls i)

def beats {k : ℕ} (r : Fin k → Word) (s : ℕ) :=
  ∃ w : Word, s < w.length ∧ ∀ i, w.Sublist (r i)

def slot (M : ℕ) (p : Prop) : Word :=
  (if p then [dot] else []) ++ List.replicate M mark

def code {α : Type} (M : ℕ) (l : List α) (p : α → Prop) :=
  l.flatMap (fun a => slot M (p a))

def hits {α : Type} (l : List α) (p : α → Prop) :=
  (l.filter fun a => decide (p a)).length

abbrev Vector := ℕ → Prop

def covers {k : ℕ} (l : List ℕ) (x : Fin k → Vector) :=
  ∀ c ∈ l, ∃ i, x i c

def permits {k : ℕ} (i : Fin k) (v : Vector) (a : ℕ × Fin k) :=
  (i < a.2 → ¬ v a.1) ∧ (i = a.2 → v a.1)

def cols (k : ℕ) (l : List ℕ) :=
  l.flatMap (fun c => (List.finRange k).map (fun i => (c,i)))

def countCols (k : ℕ) (l : List ℕ) := k*l.length

def raw (l : List ℕ) (i : Fin k) (v : Vector) :=
  code (countCols k l) (cols k l) (permits i v)

def low (k : ℕ) (l : List ℕ) := countCols k l * countCols k l + l.length - 1

def floorWord (k : ℕ) (l : List ℕ) : Word := List.replicate (low k l) flat

def payload (l : List ℕ) (i : Fin k) (v : Vector) :=
  if i.val = 0 then floorWord k l ++ raw l i v else raw l i v ++ floorWord k l

def maxSize (k : ℕ) (l : List ℕ) :=
  countCols k l * countCols k l + countCols k l + low k l

def choiceLists (l : List ℕ) (X : Fin k → List Vector) :=
  fun i => (X i).map (payload l i)

def feasible (l : List ℕ) (X : Fin k → List Vector) :=
  ∃ x : Fin k → Vector, (∀ i, x i ∈ X i) ∧ covers l x

def factor (f : Frame k) (i : Fin k) :=
  2 * reserveSize f 1 1 * f.v i * (f.a i + 1) + 3*(2*(k+1) + (f.a i+1) + 1)

def equalize (r : Fin k → Word) (m : ℕ) (i : Fin k) :=
  r i ++ List.replicate (m - (r i).length) filler

def strings (f : Frame k) (l : List ℕ) (X : Fin k → List Vector) (N : ℕ) :=
  let D := maxSize k l
  instanceRow f D ((k+1)*D) (reserveSize f D N) (cycleRows (choiceLists l X))

def threshold (f : Frame k) (l : List ℕ) (N : ℕ) :=
  let D := maxSize k l
  scoreBase f D ((k+1)*D) (reserveSize f D N) N (low k l) (slack N)

def grouped {α : Type} (l : List ℕ) (choices : Fin k → List α) (sat : Fin k → α → ℕ → Prop) :=
  ∃ pick : Fin k → α, (∀ i, pick i ∈ choices i) ∧ ∀ c ∈ l, ∃ i, sat i (pick i) c

end BinaryPad

namespace BinaryPadChallenge
open BinaryPad Finset BinaryPad.Letter
open scoped Classical

theorem exists_tight (k : ℕ) (hk : 3 ≤ k) : ∃ f : Frame k, Tight f ∧ ∀ i, 1 < f.a i := by
  sorry

theorem one_slot {k : ℕ} (f : Frame k) (t : Tight f) (i : Fin k) :
    ∃ b : Fin k → ℕ, (∑ j, b j) = f.L - f.v i + 1 ∧
    (∀ j, f.L - f.v i ≤ f.a j * b j) ∧
    ∀ j, f.a i * b j = (f.a i-1) * f.v j + (if j = i then 1 else 0) := by
  sorry

theorem tape_upper {k : ℕ} (f : Frame k) (t : Tight f) (w : Word) (x : Fin k → ℕ)
    (h : ∀ i, w.Sublist (tape (f.a i) (x i))) : w.length ≤ ∑ i, x i := by
  sorry

theorem allocation {k : ℕ} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (T : ℕ) (x : Fin k → ℕ) (h : (∑ i, (f.a i-1)*x i) ≤ T) :
    Room f (fun j => T*f.v j + x j) := by
  sorry

theorem reserve {a B D P Q : ℕ} {x y : Word} {l : List Word}
    {all ws : List Word} (b : Bits x) (e : Bits y)
    (c : ∀ w ∈ l, Clean w) (u : ∀ w ∈ l, w ∈ all) (m : ∀ w ∈ ws, Clean w)
    (h : (x ++ thin ws ++ y).Sublist (guarded a D B P Q l)) :
    ∃ n, (x ++ y).Sublist (tape a n) ∧
      n + D * cost all ws ≤ P + D*l.length + Q := by
  sorry

theorem extract {a B D : ℕ} {x : Word} {l : List Word} (ok : ∀ w ∈ l, Clean w ∧ w.length ≤ D) (h : x.Sublist (row a 0 B l)) :
    ∃ ws : List Word, ∃ U : ℕ, U + ws.length = l.length ∧ (thin ws).Sublist x ∧
      (∀ u ∈ ws, Clean u ∧ u.length ≤ D ∧ fits l u) ∧
      x.length ≤ (B+D)*U + 2*B*ws.length + mass ws := by
  sorry

theorem selection {k : ℕ} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (D B T N e : ℕ) (ls : Fin k → List Word) (hk : 0 < k)
    (room : reserveSize f D N ≤ T) (big : (k+1)*D ≤ B)
    (len : ∀ i, (ls i).length = N) (payload : ∀ i, ∀ w ∈ ls i, Clean w ∧ w.length ≤ D)
    (base : Word) (size : base.length = e) (common : ∀ i, ∀ z ∈ ls i, base.Sublist z) :
    beats (instanceRow f D B T (cycleRows ls)) (scoreBase f D B T N e (slack N)) ↔
      ¬ Lonely ls e := by
  sorry

theorem code_upper {α : Type} {k : ℕ} (hk : 0 < k) (M : ℕ) (l : List α)
    (p : Fin k → α → Prop) (bound : l.length ≤ M) (x : Word)
    (s : ∀ i, x.Sublist (code M l (p i))) :
    x.length ≤ M*l.length + hits l (fun a => ∀ i, p i a) := by
  sorry

theorem column_test {k : ℕ} (l : List ℕ) (x : Fin k → BinaryPad.Vector) :
    let H := hits (cols k l) (fun a => ∀ i, permits i (x i) a)
    H ≤ l.length ∧ (l.length ≤ H ↔ covers l x) := by
  sorry

theorem payload_test (k : ℕ) (hk : 2 ≤ k) (l : List ℕ) (hl : 0 < l.length)
    (x : Fin k → BinaryPad.Vector) :
    beats (fun i => payload l i (x i)) (low k l) ↔ covers l x := by
  sorry

theorem list_test (k : ℕ) (hk : 2 ≤ k) (l : List ℕ) (hl : 0 < l.length)
    (X : Fin k → List BinaryPad.Vector) :
    ¬ Lonely (choiceLists l X) (low k l) ↔ feasible l X := by
  sorry

theorem linear_length {k : ℕ} (f : Frame k) (D N : ℕ) (ls : Fin k → List Word)
    (len : ∀ i, (ls i).length = N) (ok : ∀ i, ∀ w ∈ ls i, w.length ≤ D) (i : Fin k) :
    (instanceRow f D ((k+1)*D) (reserveSize f D N) (cycleRows ls) i).length ≤
      factor f i * N * D := by
  sorry

theorem equalize_ok {k : ℕ} (r : Fin k → Word) (j : Fin k)
    (big : ∀ i, (r i).length ≤ (r j).length) (free : filler ∉ r j) (s : ℕ) :
    (∀ i, (equalize r (r j).length i).length = (r j).length) ∧
    (beats (equalize r (r j).length) s ↔ beats r s) := by
  sorry

theorem global_test {k : ℕ} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i) (hk : 3 ≤ k)
    (l : List ℕ) (hl : 0 < l.length) (X : Fin k → List BinaryPad.Vector) (N : ℕ)
    (size : ∀ i, (X i).length = N) :
    (beats (strings f l X N) (threshold f l N) ↔ feasible l X) ∧
    (∀ i, (strings f l X N i).length ≤ factor f i * N * maxSize k l) ∧
    (∀ i, Letter.filler ∉ strings f l X N i) := by
  sorry

theorem equal_test {k : ℕ} {α : Type} (f : Frame k) (t : Tight f) (ok : ∀ i, 1 < f.a i)
    (hk : 3 ≤ k) (l : List ℕ) (hl : 0 < l.length) (choices : Fin k → List α)
    (sat : Fin k → α → ℕ → Prop) (N : ℕ) (size : ∀ i, (choices i).length = N) :
    let v := fun i => (choices i).map (sat i)
    let r := strings f l v N
    ∃ j, (∀ i, (equalize r (r j).length i).length = (r j).length) ∧
      (r j).length ≤ factor f j * N * maxSize k l ∧
      (beats (equalize r (r j).length) (threshold f l N) ↔ grouped l choices sat) := by
  sorry

end BinaryPadChallenge
