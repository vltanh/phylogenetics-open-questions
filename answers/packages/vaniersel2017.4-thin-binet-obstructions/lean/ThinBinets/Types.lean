module

public import ThinBinets.Defs

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

/-- A rooted split expression on an ambient taxon set. Each terminal block is parallel. -/
inductive Plan (X : Type) where
  | tips
  | split (serial : Bool) (left : X → Bool) (a b : Plan X)

variable {X Y : Type}

def Plan.call : Plan X → X → X → Fin 3
  | .tips, _, _ => 0
  | .split s l a b, x, y =>
    if l x then
      if l y then a.call x y else if s then 1 else 0
    else if l y then (if s then 2 else 0)
    else b.call x y

def Plan.pull (f : Y → X) : Plan X → Plan Y
  | .tips => .tips
  | .split s l a b => .split s (l ∘ f) (a.pull f) (b.pull f)

def Expr.plan {n : ℕ} : Expr n → Plan (Fin n)
  | .leaf _ => .tips
  | .join s a b => .split s (fun x => decide (x ∈ a.labels)) a.plan b.plan

def comparePair (a b c d : ℕ) : Fin 3 :=
  if a < b ∧ c < d then 1 else if b < a ∧ d < c then 2 else 0

def Represents (t : Plan X) (f g : X → ℕ) :=
  Injective f ∧ Injective g ∧
    ∀ x y, t.call x y = comparePair (f x) (f y) (g x) (g y)

def Rank [Fintype X] (f : X → ℕ) (x : X) := (univ.filter fun y => f y < f x).card

def block [Fintype X] (k : ℕ) (f : X → ℕ) (x : X) : ℕ :=
  Rank f x / (Fintype.card X / k + 1)

abbrev Board (k : ℕ) := Fin k × Fin k

abbrev Reward (X : Type) := X → X → Fin 3 → ℝ

def Bounded (w : Reward X) := ∀ x y c, 0 ≤ w x y c ∧ w x y c ≤ 1

def score [Fintype X] (w : Reward X) (t : Plan X) :=
  ∑ x, ∑ y, w x y (t.call x y)

def collision [Fintype X] (k : ℕ) (f : X → ℕ) (x y : X) : ℝ :=
   if x ≠ y ∧ block k f x = block k f y then 1 else 0

def flat [Fintype X] (k : ℕ) (f g : X → ℕ) (x y : X) : Fin 3 :=
  comparePair (block k f x) (block k f y) (block k g x) (block k g y)

def loss (X : Type) [Fintype X] (k : ℕ) := (Fintype.card X : ℝ) ^ 2 / k

end
end ThinBinets
