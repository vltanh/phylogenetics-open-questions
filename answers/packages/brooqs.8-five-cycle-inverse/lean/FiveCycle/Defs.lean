import Mathlib

-- BEGIN SHARED DEFINITIONS
noncomputable section
namespace FiveCycle

abbrev Mat := Fin 5 → Fin 5 → ℝ
abbrev Order := Fin 5 → Fin 5

def Stochastic (g x y z : ℝ) : Prop :=
  0 < g ∧ g < 1 ∧ 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧ 0 < z ∧ z < 1

def ca (g x y z : ℝ) : ℝ := (1-g)*(1-y)*(z+3)
def cb (g x y z : ℝ) : ℝ := (1-g)*(y+3)*(1-z)
def cc (g x y z : ℝ) : ℝ := g*(y+3)*(1-x)
def cd (g x y z : ℝ) : ℝ := g*(1-y)*(x+3)
def mixed (g x z : ℝ) : ℝ := g*x+(1-g)*z

/-- Canonical quartet categories are ab|cd, ac|bd, ad|bc. -/
def ray (t : ℝ) : Fin 3 → ℝ := ![1-2*t/3,t/3,t/3]
def law (g a b : ℝ) : Fin 3 → ℝ :=
  ![g*(1-2*a/3)+(1-g)*b/3, g*a/3+(1-g)*b/3,
    g*a/3+(1-g)*(1-2*b/3)]

/-- Row k omits component k; one lineage is sampled from each remaining component. -/
def quartetTable (g x y z : ℝ) : Fin 5 → Fin 3 → ℝ :=
  ![ray y, law g y z, law g (x*y) z, law g x (y*z), law g x y]

def fromUpper (u : Fin 10 → ℝ) : Mat :=
  ![![0,u 0,u 1,u 2,u 3], ![u 0,0,u 4,u 5,u 6],
    ![u 1,u 4,0,u 7,u 8], ![u 2,u 5,u 7,0,u 9],
    ![u 3,u 6,u 8,u 9,0]]

/-- Literal BROOQS sum, with three terms for each pair of five components. -/
def aggregate (c : Fin 5 → Fin 3 → ℝ) : Mat := fromUpper
  ![c 2 0+c 3 0+c 4 0, c 1 0+c 3 1+c 4 1,
    c 1 1+c 2 1+c 4 2, c 1 2+c 2 2+c 3 2,
    c 0 0+c 3 2+c 4 2, c 0 1+c 2 2+c 4 1,
    c 0 2+c 2 1+c 3 1, c 0 2+c 1 2+c 4 0,
    c 0 1+c 1 1+c 3 0, c 0 0+c 1 0+c 2 0]

def population (g x y z : ℝ) : Mat := aggregate (quartetTable g x y z)
def rowSum (F : Mat) (i : Fin 5) : ℝ := F i 0+F i 1+F i 2+F i 3+F i 4

def chart (A B C D E : ℝ) : Mat := fromUpper
  ![(-A-B+3*C+D+E+6)/6, (-A-B-C+D-E+6)/6,
    (A-B-C-D-E+6)/6, (A+3*B-C-D+E+6)/6,
    (3*A+B-C+D-E+6)/6, (-A+B-C-D-E+6)/6,
    (-A-B-C-D+E+6)/6, (-A+B+C-D+3*E+6)/6,
    (-A-B+C-D-E+6)/6, (A-B+C+3*D-E+6)/6]

def delta (F : Mat) (i j : Fin 5) : ℝ :=
  F i (j+1)+F (i+1) j-F i j-F (i+1) (j+1)

def contrasts (F : Mat) : Fin 5 → ℝ :=
  ![delta F 0 2,delta F 0 3,delta F 1 3,delta F 1 4,delta F 2 4]

def polynomial (S T t : ℝ) : ℝ := 4*t^2+(8+S-T)*t+3*S+T-12
def discriminant (S T : ℝ) : ℝ := (8+S-T)^2-16*(3*S+T-12)
def middleRoot (S T : ℝ) : ℝ := (Real.sqrt (discriminant S T)-(8+S-T))/8

def mass (U V y : ℝ) : ℝ := (V/(1-y)+U/(y+3))/4
def edge (U V y : ℝ) : ℝ := 1-U/(mass U V y*(y+3))

def Certificate (A B C D y : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ 0 < y ∧ y < 1 ∧
  polynomial (A+D) (B+C) y = 0 ∧
  3*C*(1-y) < D*(y+3) ∧ 3*B*(1-y) < A*(y+3)

def ImageTest (A B C D : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ 3*(A+D)+(B+C) < 12 ∧
  let y := middleRoot (A+D) (B+C)
  3*C*(1-y) < D*(y+3) ∧ 3*B*(1-y) < A*(y+3)

def orders : List Order :=
  [![0,1,2,3,4], ![0,1,2,4,3], ![0,1,3,2,4], ![0,1,3,4,2],
   ![0,1,4,2,3], ![0,1,4,3,2], ![0,2,1,3,4], ![0,2,1,4,3],
   ![0,2,3,1,4], ![0,2,4,1,3], ![0,3,1,2,4], ![0,3,2,1,4]]
def reorder (F : Mat) (o : Order) : Mat := fun i j => F (o i) (o j)
def NonnegativeOrder (F : Mat) (o : Order) : Prop :=
  ∀ k, 0 ≤ contrasts (reorder F o) k

end FiveCycle
-- END SHARED DEFINITIONS
