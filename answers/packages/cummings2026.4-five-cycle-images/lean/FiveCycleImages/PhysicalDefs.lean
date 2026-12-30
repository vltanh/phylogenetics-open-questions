module

public import FiveCycleImages.BarrierDefs

@[expose] public noncomputable section

namespace FiveCycleImages


/-- Visible edge probabilities, ordered within each direct row, and inheritance t. -/
structure Visible where
  d : ℝ
  t : ℝ
  l : ℝ
  x : ℝ
  z : ℝ

def interior (v : Visible) : Prop :=
  unit v.d ∧ unit v.t ∧ unit v.l ∧ unit v.x ∧ unit v.z

def effective (j : Row) (v : Visible) : Params :=
  let y := (1-v.t)*v.l
  match j with
  | .B | .AB => ⟨v.d,v.t,y,v.x,v.z^6⟩
  | .C => ⟨v.d,v.t,y,v.t*v.x,v.z^6⟩
  | .BC => ⟨v.d,v.t,y,v.x,v.t*v.z*v.x⟩
  | .CD => ⟨v.x*v.d,v.t,y,v.x,v.t*v.z⟩

def physical (j : Row) (p : Params) : Visible :=
  let l := p.y / (1-p.t)
  let sixth := p.z ^ (6 : ℝ)⁻¹
  match j with
  | .B | .AB => ⟨p.b,p.t,l,p.x,sixth⟩
  | .C => ⟨p.b,p.t,l,p.x/p.t,sixth⟩
  | .BC => ⟨p.b,p.t,l,p.x,p.z/(p.t*p.x)⟩
  | .CD => ⟨p.b/p.x,p.t,l,p.x,p.z/p.t⟩

def middle (a b c : Fin 4) : Prop := (a < b ∧ b < c) ∨ (c < b ∧ b < a)

/-- A weak crossing minimum on an ordinary triple, indexed by each potential middle. -/
def weakCrossing (a b c : Fin 4) (x y z : ℝ) : Prop :=
  (middle b a c → x ≤ y) ∧ (middle a c b → z ≤ y)

/-- Quartet marginal, omitting the indexed label. Pair the first remaining label
with each of the other three in alphabetical order. -/
def quartet (u : CF) : Fin 5 → Fin 3 → ℝ :=
  ![![u 0+u 3+u 8+u 11+u 12, u 1+u 5+u 6+u 10+u 13, u 2+u 4+u 7+u 9+u 14],
    ![u 0+u 3+u 4+u 5+u 12, u 1+u 6+u 7+u 8+u 13, u 2+u 9+u 10+u 11+u 14],
    ![u 0+u 1+u 2+u 3+u 12, u 4+u 6+u 7+u 8+u 14, u 5+u 9+u 10+u 11+u 13],
    ![u 0+u 1+u 2+u 6+u 13, u 3+u 4+u 5+u 7+u 14, u 8+u 9+u 10+u 11+u 12],
    ![u 0+u 1+u 2+u 9+u 14, u 3+u 4+u 5+u 10+u 13, u 6+u 7+u 8+u 11+u 12]]

def strictOrder (u : CF) : Prop :=
  ∀ i : Fin 5, i ≠ 0 → quartet u i 1 < quartet u i 0 ∧ quartet u i 1 < quartet u i 2

def sameOrder (b c d e : Fin 4) : Prop :=
  (b = 0 ∧ c = 1 ∧ d = 2 ∧ e = 3) ∨ (b = 3 ∧ c = 2 ∧ d = 1 ∧ e = 0)

/-- Necessary conditions for a competing topology. The rank constraints apply
when the hybrids agree. The root test uses the common reading order. -/
def compatible (v : CF) (h : Fin 5) (b c d e : Fin 4) (k : Row) (g : Bool) : Prop :=
  (∃ i l, i ≠ l ∧ (∀ j, quartet v h i ≤ quartet v h j) ∧
    (∀ j, quartet v h l ≤ quartet v h j)) ∧
  (h = 0 → b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    weakCrossing b c d (quartet v 4 0) (quartet v 4 1) (quartet v 4 2) ∧
    weakCrossing c d e (quartet v 1 0) (quartet v 1 1) (quartet v 1 2)) ∧
  (h = 0 → sameOrder b c d e → fits k g v)

end FiveCycleImages
