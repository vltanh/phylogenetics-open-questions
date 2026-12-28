module

public import StemShift.ConeDefs

@[expose] public noncomputable section
namespace StemShift.Example
open scoped Classical

/-- Edge values in the rooted cone with children t and v and arcs vt and vu. -/
structure Edges where
  a : ℝ
  d : ℝ
  b : ℝ
  c : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  ha : 0 < a
  hd : 0 < d
  hb : 0 < b
  hc : 0 < c
  hx : 0 < x
  hy : 0 < y
  hz : 0 < z
  hw : 0 < w

variable (e : Edges)

def rootArms (p q : ℝ) : Prop :=
  (p = e.a+e.x ∧ q = e.d+e.b+e.w) ∨ (p = e.d+e.b+e.z ∧ q = e.a+e.y)

def lowerArms (p q : ℝ) : Prop :=
  (p = e.c+e.x ∧ q = e.b+e.w) ∨ (p = e.b+e.z ∧ q = e.c+e.y)

def row (p q : ℝ) : Set ℝ :=
  {h | (h = 0 ∧ rootArms e p q) ∨
       (h = e.d ∧ lowerArms e p q) ∨
       ((h = e.a ∨ h = e.d+e.c) ∧ p = e.x ∧ q = e.y) ∨
       (h = e.d+e.b ∧ p = e.z ∧ q = e.w)}

def base (p q : ℝ) : Set ℝ :=
  {h | (h = 0 ∧ rootArms e p q) ∨
       ((h = e.a ∨ h = e.d+e.a) ∧ p = e.x ∧ q = e.y)}

def fits (D : Finset ℝ) : Prop :=
  ∃ S : ℝ × ℝ → Set ℝ, (∀ k t, t ∈ S k → 0 ≤ t) ∧
    ∀ k, adds D (S k) (row e k.1 k.2)

def equalities : Prop :=
  e.b = e.a ∧ e.c = e.d+e.a ∧ e.z = e.x ∧ e.w = e.y

end StemShift.Example
