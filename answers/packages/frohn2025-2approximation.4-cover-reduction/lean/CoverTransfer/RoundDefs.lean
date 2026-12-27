module

public import CoverTransfer.PairDefs

set_option autoImplicit false

@[expose] public section

namespace CoverTransfer

open Finset
open scoped BigOperators

noncomputable section

open scoped Classical

variable {V E S J : Type}

def weight (p : S → ℝ) (A : Finset S) := ∑ i ∈ A, p i

def distribution [Fintype S] (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

def truncated [Fintype S] [LinearOrder S] (p q : S → ℝ) :=
  distribution q ∧ (∀ i, q i ≤ 2*p i) ∧ ∀ i j, i < j → 0 < q j → q i = 2*p i

def initialSet [LinearOrder S] (A : Finset S) :=
  ∀ i ∈ A, ∀ j, j < i → j ∈ A

def tv [Fintype S] (p q : S → ℝ) := ∑ i, max (p i - q i) 0

def avg [Fintype S] (p u : S → ℝ) := ∑ i, p i * u i

def change (s t : S) : ℝ := if s = t then 0 else 1

def pointMass (s : S) (t : S) : ℝ := if s = t then 1 else 0

structure Forest (V E : Type) where
  src : E → V
  dst : E → V
  rank : V → ℕ
  forward : ∀ e, rank (src e) < rank (dst e)
  unique : Function.Injective dst

def treeCost [Fintype V] (F : Forest V E) (A : Finset E) (u : V → S → ℝ)
    (x : V → S) :=
  (∑ v, u v (x v)) + ∑ e ∈ A, change (x (F.src e)) (x (F.dst e))

def treeLP [Fintype V] [Fintype S] (F : Forest V E) (A : Finset E)
    (u q : V → S → ℝ) :=
  (∑ v, avg (q v) (u v)) + ∑ e ∈ A, tv (q (F.src e)) (q (F.dst e))

structure Demand (V S : Type) where
  left : V
  right : V
  wanted : Finset S

def fine (A : Finset S) (s : S) : ℝ := if s ∈ A then 0 else 1

def side (d : Demand V S) (p : V → S → ℝ) :=
  if weight (p d.left) d.wanted ≤ weight (p d.right) d.wanted then d.right else d.left

def due (d : Demand V S) (p : V → S → ℝ) :=
  max (1 - weight (p d.left) d.wanted - weight (p d.right) d.wanted) 0

def assigned [Fintype J] (D : J → Demand V S) (p u : V → S → ℝ) (v : V) (s : S) :=
  u v s + ∑ j, if side (D j) p = v then fine (D j).wanted s else 0

def spsCost [Fintype V] [Fintype E] [Fintype J] (F : Forest V E) (D : J → Demand V S)
    (u : V → S → ℝ) (x : V → S) :=
  treeCost F univ u x + ∑ j, min (fine (D j).wanted (x (D j).left))
    (fine (D j).wanted (x (D j).right))

def spsLP [Fintype V] [Fintype E] [Fintype J] [Fintype S] (F : Forest V E)
    (D : J → Demand V S) (u p : V → S → ℝ) :=
  treeLP F univ u p + ∑ j, due (D j) p

/-- Eliminate a leaf by adding its message at its parent. -/
def absorb (u : V → S → ℝ) (a b : V) (m : S → ℝ) (v : V) (s : S) :=
  u v s + (if v = a then m s else 0) - if v = b then u b s else 0

def switchTree [Fintype V] [Fintype E] [Fintype J] (F : Forest V E) (D : J → Demand V S)
    (u : V → S → ℝ) (x : V → S) (choose : J → Bool) :=
  treeCost F univ u x + ∑ j, fine (D j).wanted
    (x (if choose j then (D j).right else (D j).left))

structure Twig (V S : Type) where
  left : V
  right : V
  cost : S → ℕ
  base : ℕ
  low : ∀ s, base ≤ cost s
  attain : ∃ s, cost s = base

def preferred [Fintype S] (d : Twig V S) : Demand V S :=
  ⟨d.left,d.right,univ.filter fun s => d.cost s = d.base⟩

def twigFee (d : Twig V S) (a b : S) := (d.cost b : ℝ) + change a b

def twigTotal [Fintype V] [Fintype E] [Fintype J] (F : Forest V E) (D : J → Twig V S)
    (u : V → S → ℝ) (x : V → S) (choose : J → Bool) (z : J → S) :=
  treeCost F univ u x + ∑ j, twigFee (D j)
    (x (if choose j then (D j).right else (D j).left)) (z j)

end
end CoverTransfer
