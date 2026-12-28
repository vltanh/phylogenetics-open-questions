module

public import CoopVerify.DualDefs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

/-- Each test gives colors on the ends of the routes and pins selected core vertices. -/
structure CoreQuery (V D I : Type) where
  first : D → V
  last : D → V
  left : I → D → Bool
  right : I → D → Bool
  pins : I → (V → Bool) → Prop

variable {V E D I : Type}

def CoreQuery.ok (Q : CoreQuery V D I) (H : Supply V E) (r : D → List E) : Prop :=
  (∀ d, Journey H (Q.first d) (r d) (Q.last d)) ∧
  ∀ i, ∃ c, Q.pins i c ∧ ∀ d,
    delta (Q.left i d) (c (Q.first d)) + H.changes c (r d) +
      delta (c (Q.last d)) (Q.right i d) = delta (Q.left i d) (Q.right i d)

def Best (H : Supply V E) (w : E → ℕ) (x y : V) (r : List E) : Prop :=
  Journey H x r y ∧ ∀ p, Journey H x p y → price w r ≤ price w p

def CoreQuery.available (Q : CoreQuery V D I) (H : Supply V E) : Prop :=
  ∀ d, ∃ p, Journey H (Q.first d) p (Q.last d)

end
end CoopVerify
