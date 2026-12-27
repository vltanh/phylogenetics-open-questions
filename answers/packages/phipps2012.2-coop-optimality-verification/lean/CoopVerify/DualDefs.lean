module

public import CoopVerify.Defs

set_option autoImplicit false

@[expose] public section

namespace CoopVerify

open Finset
open scoped NNReal BigOperators

noncomputable section

open scoped Classical

/-- The dual may have parallel edges. -/
structure Supply (V E : Type) where
  endpoints : E → V × V

variable {V E D I P : Type}

def delta (x y : Bool) : ℕ := if x = y then 0 else 1

def Supply.step (H : Supply V E) (c : V → Bool) (e : E) :=
  delta (c (H.endpoints e).1) (c (H.endpoints e).2)

inductive Journey (H : Supply V E) : V → List E → V → Prop
  | stay (x : V) : Journey H x [] x
  | move {x y z : V} {e : E} {w : List E} :
      H.endpoints e = (x,y) ∨ H.endpoints e = (y,x) → Journey H y w z →
      Journey H x (e :: w) z

def price (w : E → ℕ) (p : List E) := (p.map w).sum

def Supply.changes (H : Supply V E) (c : V → Bool) := price (H.step c)

/-- Each cut request fixes the separation of both ends of each commodity. -/
structure Requests (V D I : Type) where
  src : D → V
  dst : D → V
  extendsCut : I → (V → Bool) → Prop
  demand : I → D → ℕ
  fixed : ∀ i c, extendsCut i c → ∀ d, delta (c (src d)) (c (dst d)) = demand i d

variable [Fintype E] [DecidableEq E] [Fintype D] [Fintype P]

def load (m : D → P → ℝ≥0) (r : D → P → List E) (e : E) : ℝ≥0 :=
  ∑ d, ∑ p, m d p * (List.count e (r d p) : ℝ≥0)

def cost (w : D → ℝ≥0) (r : D → List E) (e : E) : ℝ≥0 :=
  ∑ d, w d * (List.count e (r d) : ℝ≥0)

def requested (T : Requests V D I) (w : D → ℝ≥0) (i : I) :=
  ∑ d, w d * (T.demand i d : ℝ≥0)

def charge (H : Supply V E) (L : E → ℝ≥0) (c : V → Bool) :=
  ∑ e, L e * (H.step c e : ℝ≥0)

def RealizesCuts (H : Supply V E) (T : Requests V D I) (w : D → ℝ≥0)
    (L : E → ℝ≥0) : Prop :=
  ∀ i, (∀ c, T.extendsCut i c → requested T w i ≤ charge H L c) ∧
    ∃ c, T.extendsCut i c ∧ charge H L c = requested T w i

def Tight (H : Supply V E) (T : Requests V D I) (r : D → List E) : Prop :=
  (∀ d, Journey H (T.src d) (r d) (T.dst d)) ∧
    ∀ i, ∃ c, T.extendsCut i c ∧ ∀ d, H.changes c (r d) = T.demand i d

def combined (H : Supply V E) [Fintype I] (c : I → V → Bool) (e : E) : ℕ :=
  ∑ i, H.step (c i) e

end
end CoopVerify
