module

public import TwoCycleChains.Defs

@[expose] public noncomputable section
namespace TwoCycleChains
open scoped BigOperators

/-- Survival of all four singleton lineages through a parallel pair. -/
def survive4 (g x y : ℝ) : ℝ :=
  g^4*x^6 + (1-g)^4*y^6 + 4*g^3*(1-g)*x^3 + 4*g*(1-g)^3*y^3 +
    6*g^2*(1-g)^2*x*y

/-- Shift of the centered middle probability under independent inheritance. -/
def offset4 (g x y : ℝ) : ℝ :=
  4*g^2*(1-g)^2*(1-x)*(1-y) -
    2/3*g^3*(1-g)*(1-x)^2*(x+2) - 2/3*g*(1-g)^3*(1-y)^2*(y+2)

inductive Segment where
  | edge (z : ℝ)
  | cycle (g x y : ℝ)

/-- A, B, D and the intercept in the centered four-lineage response. -/
abbrev Summary := Fin 4 → ℝ

def combine (s t : Summary) : Summary :=
  ![s 0*t 0,s 1*t 1,s 2*t 2,s 3+s 2*t 3]

def signature : Segment → Summary
  | .edge z => ![z,z^3,z^6,0]
  | .cycle g x y => ![survive2 g x y,survive3 g x y,survive4 g x y,offset4 g x y]

def summary : List Segment → Summary
  | [] => ![1,1,1,0]
  | s :: ps => combine (signature s) (summary ps)

def act {n : ℕ} (P : Kernel n) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, P i j * v j

/-- With all four separate, q is the outside-middle probability minus a third. -/
def profile (q : ℝ) (i : Fin 6) : ℝ :=
  if i = 0 then 1/3 + q else middleWeight i

def read4 (s : Summary) (q : ℝ) : ℝ := s 3 + s 2*q

def step4 : Segment → Kernel 6
  | .edge z => edge4 z
  | .cycle g x y => cycle4 g x y

def product4 : List Segment → Kernel 6
  | [] => fun i j => if i=j then 1 else 0
  | s :: ps => mulK (step4 s) (product4 ps)

def step3 : Segment → Kernel 7
  | .edge z => edge3 z
  | .cycle g x y => cycle3 g x y

def product3 : List Segment → Kernel 7
  | [] => kernel3 1 1
  | s :: ps => mulK (step3 s) (product3 ps)

def Equivalent (ps qs : List Segment) : Prop :=
  product3 ps = product3 qs ∧ ∀ q, act (product4 ps) (profile q) = act (product4 qs) (profile q)

def interior (z : ℝ) : Prop := 0 < z ∧ z < 1

def physical : Segment → Prop
  | .edge z => interior z
  | .cycle g x y => interior g ∧ interior x ∧ interior y

def admissible (ps : List Segment) : Prop := ∀ s ∈ ps, physical s

/-- The ABCEF observations in the caterpillar with a chain above ABCD.
Deleting D combines the ordinary edges below the chain. -/
def graft3 (ps : List Segment) : ℝ × ℝ :=
  let P := mulK (edge3 (1/4)) (mulK (product3 ps) (edge3 (1/2)))
  ((P 0 0 + P 0 2 + P 0 3)/6,P 0 0*(1-quintetScore (edge4 (1/2)))/4)

/-- Forest law on ABC at the D split. The possible first pair AB has index one. -/
def lowerABC (i : Fin 7) : ℝ := (edge3 (1/2) 0 i + edge3 (1/2) 1 i)/2

/-- Outside-middle probability on ABCDE or ABCDF, including lower mergers. -/
def graft4 (ps : List Segment) (z : ℝ) : ℝ :=
  let law := act (mulK (edge4 (1/2)) (mulK (product4 ps) (edge4 z))) middleWeight
  lowerABC 0 * law 0 + (lowerABC 1 + lowerABC 2 + lowerABC 3)*law 1 +
    (lowerABC 4 + lowerABC 5 + lowerABC 6)*law 3

def tests (ps : List Segment) : (ℝ × ℝ) × ℝ × ℝ :=
  (graft3 ps,graft4 ps (1/2),graft4 ps (1/4))

end TwoCycleChains
