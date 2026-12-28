module

public import RootedEdgeSupport.Defs

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w

def charge (budget edits : ℕ) : ℕ := (edits + (budget - 1)) / budget

def capped {S : Type v} (d : S → S → ℕ) (b : ℕ) (s t : S) : ℕ := charge b (d s t)

def liftDistance {R : Type u} {P : Type w} [DecidableEq R]
    (p : R → P) (d : P → P → ℕ) (r s : R) : ℕ :=
  max (d (p r) (p s)) (if r = s then 0 else 1)

def forestData {V : Type u} (p : V → V → Prop) : Prop :=
  (∃ f : V → ℕ, ∀ x y, p x y → f x < f y) ∧
    ∀ {x y z}, p x z → p y z → x = y

def forget {V : Type u} (p : V → V → Prop) (x y : V) : Prop := p x y ∨ p y x

def entry {V : Type u} (p : V → V → Prop) (x : V) : Prop := ¬∃ y, p y x

end RootedEdgeSupport
