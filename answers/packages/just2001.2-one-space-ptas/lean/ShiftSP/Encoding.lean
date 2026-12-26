module
public import ShiftSP.Defs
@[expose] public noncomputable section
namespace ShiftSP
open Finset
open scoped Classical

def tag {A : Type} (a b : A) : ℝ := if a = b then 1 else 0

def unequal {A : Type} (a b : A) : ℝ := if a = b then 0 else 1

def extra {X J B : Type} (D : Code X J) (σ : X → B) (w : ℝ) : Code X (J ⊕ B) where
  cost x y := D.cost x y + w*unequal (σ x) (σ y)
  read x := Sum.elim (D.read x) (tag (σ x))
  change a y := Sum.elim (D.change a y) (fun b => w*(tag (σ a) b - tag (σ y) b))

structure Table {C A : Type} (d : C → A → A → ℝ) (M : ℝ) : Prop where
  lower : ∀ c a b, unequal a b ≤ d c a b
  upper : ∀ c a b, d c a b ≤ M
  diag : ∀ c a, d c a a = 0

structure MetricCost {A : Type} (d : A → A → ℝ) : Prop where
  pos : ∀ a b, a ≠ b → 0 < d a b
  zero : ∀ a, d a a = 0
  sym : ∀ a b, d a b = d b a
  triangle : ∀ a b c, d a c ≤ d a b + d b c

def pad {A : Type} (w : ℕ → A) (n s i : ℕ) : Option A :=
  if s ≤ i ∧ i < s+n then some (w (i-s)) else none

end ShiftSP
