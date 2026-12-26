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
