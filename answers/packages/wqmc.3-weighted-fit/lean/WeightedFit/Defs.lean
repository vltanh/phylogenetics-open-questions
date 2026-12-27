module
public import Mathlib
@[expose] public section
namespace WeightedFit
open scoped BigOperators
abbrev Six := Fin 9 → ℝ
def Positive (l : Six) : Prop := ∀ i, 0 < l i
def Homothetic (l m : Six) : Prop := ∃ r : ℝ, 0 < r ∧ ∀ i, m i = r * l i

def catI (l : Six) : Fin 15 → ℝ :=
  ![l 6,
    l 6,
    l 6,
    l 6 + l 7,
    l 6 + l 7,
    l 6 + l 7 + l 8,
    l 7,
    l 7,
    l 7 + l 8,
    l 8,
    l 7,
    l 7,
    l 7 + l 8,
    l 8,
    l 8]

def catP (l : Six) : Fin 15 → ℝ :=
  ![l 0 + l 1 + l 2 + l 3 + l 7,
    l 0 + l 1 + l 2 + l 4 + l 7 + l 8,
    l 0 + l 1 + l 2 + l 5 + l 7 + l 8,
    l 0 + l 1 + l 3 + l 4 + l 8,
    l 0 + l 1 + l 3 + l 5 + l 8,
    l 0 + l 1 + l 4 + l 5,
    l 0 + l 2 + l 3 + l 4 + l 6 + l 8,
    l 0 + l 2 + l 3 + l 5 + l 6 + l 8,
    l 0 + l 2 + l 4 + l 5 + l 6,
    l 0 + l 3 + l 4 + l 5 + l 6 + l 7,
    l 1 + l 2 + l 3 + l 4 + l 6 + l 8,
    l 1 + l 2 + l 3 + l 5 + l 6 + l 8,
    l 1 + l 2 + l 4 + l 5 + l 6,
    l 1 + l 3 + l 4 + l 5 + l 6 + l 7,
    l 2 + l 3 + l 4 + l 5 + l 7]

def catSame (l m : Six) : Prop :=
  ∀ q, catI l q * catP m q = catI m q * catP l q

noncomputable def catWeight (l : Six) (q : Fin 15) : ℝ :=
  2 * catI l q / (catP l q + 2 * catI l q)

def balI (l : Six) : Fin 15 → ℝ :=
  ![l 6 + l 7,
    l 6,
    l 6,
    l 6,
    l 6,
    l 6 + l 8,
    l 7,
    l 7,
    l 8,
    l 8,
    l 7,
    l 7,
    l 8,
    l 8,
    l 7 + l 8]

def balP (l : Six) : Fin 15 → ℝ :=
  ![l 0 + l 1 + l 2 + l 3,
    l 0 + l 1 + l 2 + l 4 + l 7 + l 8,
    l 0 + l 1 + l 2 + l 5 + l 7 + l 8,
    l 0 + l 1 + l 3 + l 4 + l 7 + l 8,
    l 0 + l 1 + l 3 + l 5 + l 7 + l 8,
    l 0 + l 1 + l 4 + l 5,
    l 0 + l 2 + l 3 + l 4 + l 6 + l 8,
    l 0 + l 2 + l 3 + l 5 + l 6 + l 8,
    l 0 + l 2 + l 4 + l 5 + l 6 + l 7,
    l 0 + l 3 + l 4 + l 5 + l 6 + l 7,
    l 1 + l 2 + l 3 + l 4 + l 6 + l 8,
    l 1 + l 2 + l 3 + l 5 + l 6 + l 8,
    l 1 + l 2 + l 4 + l 5 + l 6 + l 7,
    l 1 + l 3 + l 4 + l 5 + l 6 + l 7,
    l 2 + l 3 + l 4 + l 5]

def balSame (l m : Six) : Prop :=
  ∀ q, balI l q * balP m q = balI m q * balP l q

noncomputable def balWeight (l : Six) (q : Fin 15) : ℝ :=
  2 * balI l q / (balP l q + 2 * balI l q)

def fibre (t : ℝ) : Six :=
  ![1-25*t, 1-25*t, 12+15*t, 12+33*t, 1+29*t, 1+29*t, 1, 1+2*t, 1+4*t]

noncomputable def profile : Fin 15 → ℝ :=
  ![2/29,2/19,2/19,1/5,1/5,3/5,1/15,1/15,1/5,2/19,1/15,1/15,1/5,2/19,2/29]

noncomputable def weightedFit {Q : Type*} [finite : Fintype Q] (a b : Q → Fin 3) (u v : Q → ℝ) : ℝ :=
  (∑ q, (if a q = b q then 2 else -1) * u q * v q) /
  (∑ q, ((u q)^2 + (v q)^2))

noncomputable def localQuartetWeight (i p : ℝ) : ℝ := 2*i/(p+2*i)

def catMatched (l : Six) : Prop :=
  l 0 = l 1 ∧ l 4 = l 5 ∧ l 2 = l 0 + l 6 ∧ l 3 = l 4 + l 8

end WeightedFit
