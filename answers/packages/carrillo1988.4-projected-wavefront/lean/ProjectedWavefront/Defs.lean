module
public import Mathlib
@[expose] public section
noncomputable section
namespace ProjectedWavefront

abbrev Price (α : Type*) := Option α → Option α → Nat
abbrev Prices (α : Type*) (k : Nat) := Fin k → Fin k → Price α
abbrev Col (α : Type*) (k : Nat) := Fin k → Option α
abbrev Aln (α : Type*) (k : Nat) := List (Col α k)
abbrev Pos (k : Nat) := Fin k → Nat
abbrev Words (α : Type*) (k : Nat) := Fin k → List α
def spell (A : Aln α k) (i : Fin k) := A.filterMap (fun q => q i)
def live (q : Col α k) := ∃ i, (q i).isSome
def valid (A : Aln α k) (w : Words α k) := (∀ q ∈ A, live q) ∧ ∀ i, spell A i = w i
def pairSum (d : Price α) (A : Aln α k) (i j : Fin k) :=
  (A.map (fun q => d (q i) (q j))).sum
def colCost (d : Prices α k) (q : Col α k) : Nat :=
  ∑ i, ∑ j, if i < j then d i j (q i) (q j) else 0
def cost (d : Prices α k) (A : Aln α k) := (A.map (colCost d)).sum
def optimum (d : Prices α k) (w : Words α k) : Nat :=
  sInf {v | ∃ A, valid A w ∧ cost d A = v}
def pairOpt (d : Price α) (u v : List α) : Nat :=
  sInf {z | ∃ A : Aln α 2, valid A ![u,v] ∧ pairSum d A 0 1 = z}

def sides (d : Price α) := (∀ a b, d (some a) none = d (some b) none) ∧
  ∀ a b, d none (some a) = d none (some b)
def zeroDiag (d : Price α) := ∀ x, d x x = 0
def allowedPrices (d : Prices α k) := ∀ i j, i < j → sides (d i j) ∧
  (∀ x y, d i j x y = 0 ↔ x = y)

def clipped (left : Pos k) : Aln α k → Aln α k
  | [] => []
  | q :: rest =>
    let q' : Col _ k := fun i => if left i = 0 then q i else none
    let next : Pos k := fun i => if (q i).isSome then left i - 1 else left i
    let tail := clipped next rest
    if (List.finRange k).any (fun i => (q' i).isSome) then q' :: tail else tail

def credit (l r : Bool) (gL gR : Nat) : Nat :=
  if l && !r then gR else if r && !l then gL else 0
def clipOne (pending : Bool) (v : Option α) := if pending then none else v
def remains (pending : Bool) (v : Option α) := pending && !v.isSome

def «prefix» (w : Words α k) (x : Pos k) (i : Fin k) := (w i).take (x i)
def suffix (w : Words α k) (x : Pos k) (i : Fin k) := (w i).drop (x i)
def finish (w : Words α k) : Pos k := fun i => (w i).length
def zero (k : Nat) : Pos k := fun _ => 0
def shift (x : Pos k) (r : Nat) : Pos k := fun i => x i + r
def bounded (w : Words α k) (x : Pos k) := ∀ i, x i ≤ (w i).length
def diag (c : Fin k) (x : Pos k) (i : Fin k) : Int := (x i : Int) - x c

def lower (d : Prices α k) (w : Words α k) : Nat :=
  ∑ i, ∑ j, if i < j then pairOpt (d i j) (w i) (w j) else 0
def region (d : Prices α k) (w : Words α k) (U : Nat) (x : Pos k) :=
  bounded w x ∧ ∀ i j, i < j →
    pairOpt (d i j) («prefix» w x i) («prefix» w x j) +
      pairOpt (d i j) (suffix w x i) (suffix w x j) + lower d w ≤
        U + pairOpt (d i j) (w i) (w j)

def common (w : Words α k) (c : Fin k) (x : Pos k) (r : Nat) :=
  bounded w (shift x r) ∧ ∀ j < r, ∀ i, (w i)[x i+j]? = (w c)[x c+j]?
def extend (w : Words α k) (c : Fin k) (x : Pos k) :=
  shift x (sSup {r | common w c x r})

def step (x : Pos k) (J : Finset (Fin k)) : Pos k :=
  fun i => x i + if i ∈ J then 1 else 0
def stepCol (w : Words α k) (x : Pos k) (J : Finset (Fin k)) : Col α k :=
  fun i => if i ∈ J then (w i)[x i]? else none

abbrev Queue (k : Nat) := Set (Nat × Pos k)
def kept (Q : Queue k) (w : Words α k) (c : Fin k) (s : Nat) (p : Pos k) :=
  ∃ x, (s,x) ∈ Q ∧ p = extend w c x ∧
    ∀ y, (s,y) ∈ Q → diag c y = diag c x → y c ≤ x c

/-- Eagerly retain all submitted seeds in this specification; kept extracts
the farthest at the start of each layer, as the online dictionary does. -/
def submitted (d : Prices α k) (w : Words α k) (c : Fin k) (U : Nat) : Nat → Queue k
  | 0 => {z | z = (0,zero k) ∧ region d w U (zero k)}
  | s+1 =>
    let Q := submitted d w c U s
    Q ∪ {z | ∃ p J, kept Q w c s p ∧ J.Nonempty ∧ bounded w (step p J) ∧
      z = (s + colCost d (stepCol w p J), step p J) ∧ s < z.1 ∧ z.1 ≤ U ∧ region d w U z.2}

def expanded (d : Prices α k) (w : Words α k) (c : Fin k) (U s : Nat) (p : Pos k) :=
  kept (submitted d w c U s) w c s p

def result (d : Prices α k) (w : Words α k) (c : Fin k) (U : Nat) : Option Nat :=
  by
    classical
    let hits := {s | s ≤ U ∧ expanded d w c U s (finish w)}
    exact if hits.Nonempty then some (sInf hits) else none

end ProjectedWavefront
