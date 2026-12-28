module

public import ThinBinets.SampleData

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type} [Fintype X]

def signBit (s : Bool) : ℝ := if s then 1 else -1

def swapBit (i : X) (σ : X → Bool) (j : X) :=
  if i = j then !(σ j) else σ j

def signedTotal (d : X → ℝ) (S : Finset X) (σ : X → Bool) :=
  ∑ i ∈ S, signBit (σ i) * d i

def partSum (d : X → ℝ) (σ : X → Bool) := ∑ i, if σ i then d i else 0

def outer (d : X → ℝ) (x : X) (σ : X → Bool) :=
  if σ x then (0:ℝ) else |partSum d σ|

def benefit (D : X → X → ℝ) (σ : X → Bool) :=
  ∑ x, outer (fun y => D x y - D y x) x σ

def singles (D : X → X → ℝ) := ∑ x, ∑ y, (D x y - D y x)^2

def totalWeight (D : X → X → ℝ) := ∑ x, ∑ y, D x y

def forward (D : X → X → ℝ) (f : X → ℕ) :=
  ∑ x, ∑ y, if f x < f y then D x y else 0

def SimpleDigraph (D : X → X → ℝ) :=
  (∀ x, D x x = 0) ∧ (∀ x y, D x y = 0 ∨ D x y = 1)

def tier (D : X → X → ℝ) (σ : X → Bool) (x : X) : Fin 3 :=
  if σ x then 1 else if 0 ≤ partSum (fun y => D x y - D y x) σ then 0 else 2

def series (f : X → ℕ) : ℕ → Plan X
  | 0 => .tips
  | n+1 => .split true (fun x => decide (f x < n)) (series f n) .tips

def directedScore (D : X → X → ℝ) (t : Plan X) :=
  ∑ x, ∑ y, if t.call x y = 1 then D x y else 0

def objective (T D : X → X → ℝ) (t : Plan X) :=
  directedScore D t + ∑ x, ∑ y, if t.call x y = 0 then T x y else 0

def partialMean (f : (X → Bool) → ℝ) (S : Finset X) (a : X → Bool) :=
  ∑ σ : X → Bool, f (fun x => if x ∈ S then a x else σ x)

inductive Exposure (f : (X → Bool) → ℝ) : Finset X → (X → Bool) → Prop where
  | start : Exposure f ∅ (fun _ => false)
  | step {S : Finset X} {a : X → Bool} {i : X} {b : Bool} :
    Exposure f S a → i ∉ S →
    partialMean f S a ≤ partialMean f (insert i S) (update a i b) →
    Exposure f (insert i S) (update a i b)

def rotateRank (σ : X → Fin 3) (o : Fin 3) (x : X) : ℕ :=
  (σ x + o).val

def sortKey (σ : X → Fin 3) (o : Fin 3) (f : X → ℕ) (x : X) :=
  rotateRank σ o x * Fintype.card X + Rank f x

def cycleWeight (a b : Fin 3) : ℝ :=
  if a = b then 0 else if a = 1 then (if b = 2 then 1 else -1)
  else if b = 1 then (if a = 0 then 1 else -1) else 0

def sweep (D : X → X → ℝ) (σ : X → Fin 3) (f g : X → ℕ) (o : Fin 3) :=
  forward D (sortKey σ o f) + forward D (sortKey σ o g)

def table (T D : X → X → ℝ) : Reward X :=
  fun x y c => if c = 0 then T x y else if c = 1 then D x y else 0

def baseRank (x : X) := (Fintype.equivFin X x).val

def Rotated (D : X → X → ℝ) (a : X → Bool) (f : X → ℕ) :=
  ∃ o : Fin 3, f = sortKey (tier D a) o baseRank ∨
    f = sortKey (tier D a) o (fun x => Fintype.card X - baseRank x)

end
end ThinBinets
