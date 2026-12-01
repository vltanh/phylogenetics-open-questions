import Mathlib

-- Independent definitions: no project proof import.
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

namespace FiveCycleChallenge

open FiveCycle
open scoped BigOperators

/-- Proposition 1: five normalized quartet rows. -/
theorem quartet_normalization (g x y z : ℝ) (k : Fin 5) :
    quartetTable g x y z k 0+quartetTable g x y z k 1+
      quartetTable g x y z k 2 = 1 := by
  sorry

/-- Proposition 1: literal CF aggregation equals the contrast chart. -/
theorem population_chart (g x y z : ℝ) :
    population g x y z = chart (ca g x y z) (cb g x y z)
      (cc g x y z) (cd g x y z) 0 := by
  sorry

/-- Proposition 1: four strictly positive contrasts. -/
theorem positive_contrasts (g x y z : ℝ) (h : Stochastic g x y z) :
    0 < ca g x y z ∧ 0 < cb g x y z ∧
    0 < cc g x y z ∧ 0 < cd g x y z := by
  sorry

/-- Propositions 1 and Theorem 5: unique zero and hybrid position. -/
theorem unique_zero (g x y z : ℝ) (h : Stochastic g x y z) (k : Fin 5) :
    contrasts (population g x y z) k = 0 ↔ k = 2 := by
  sorry

/-- Proposition 2: row normalization. -/
theorem chart_row (A B C D E : ℝ) (i : Fin 5) :
    rowSum (chart A B C D E) i = 4 := by
  sorry

/-- Proposition 2: extraction from the linear chart. -/
theorem chart_contrasts (A B C D E : ℝ) :
    contrasts (chart A B C D E) = ![A,B,E,C,D] := by
  sorry

/-- Proposition 2: exact recovery of every matrix entry. -/
theorem linear_inverse (u : Fin 10 → ℝ)
    (hrow : ∀ i, rowSum (fromUpper u) i = 4) :
    fromUpper u = chart (delta (fromUpper u) 0 2) (delta (fromUpper u) 0 3)
      (delta (fromUpper u) 1 4) (delta (fromUpper u) 2 4)
      (delta (fromUpper u) 1 3) := by
  sorry

/-- Theorem 3: two compressed sum identities. -/
theorem sums (g x y z : ℝ) :
    ca g x y z+cd g x y z = (1-y)*(3+mixed g x z) ∧
    cb g x y z+cc g x y z = (y+3)*(1-mixed g x z) := by
  sorry

/-- Theorem 3: factored quadratic equation. -/
theorem factorization (g x y z t : ℝ) :
    polynomial (ca g x y z+cd g x y z) (cb g x y z+cc g x y z) t =
      4*(t-y)*(t+2+mixed g x z) := by
  sorry

/-- Theorem 3: stochastic mixed outer edge. -/
theorem mixed_bounds (g x y z : ℝ) (h : Stochastic g x y z) :
    0 < mixed g x z ∧ mixed g x z < 1 := by
  sorry

/-- Theorems 3 and 4: uniqueness of a positive root. -/
theorem positive_root_unique (S T u v : ℝ) (hc : 3*S+T < 12)
    (hu : 0 < u) (hv : 0 < v)
    (hpu : polynomial S T u = 0) (hpv : polynomial S T v = 0) : u = v := by
  sorry

/-- Theorems 3 and 4: explicit radical root in the open unit interval. -/
theorem root_spec (S T : ℝ) (hS : 0 < S) (hc : 3*S+T < 12) :
    0 < middleRoot S T ∧ middleRoot S T < 1 ∧
    polynomial S T (middleRoot S T) = 0 := by
  sorry

/-- Theorem 3: complete parameter recovery. -/
theorem recover_forward (g x y z : ℝ) (h : Stochastic g x y z) :
    middleRoot (ca g x y z+cd g x y z) (cb g x y z+cc g x y z) = y ∧
    mass (cc g x y z) (cd g x y z) y = g ∧
    edge (cc g x y z) (cd g x y z) y = x ∧
    edge (cb g x y z) (ca g x y z) y = z := by
  sorry

/-- Theorem 3: global injectivity of the compressed stochastic map. -/
theorem population_injective (g x y z g' x' y' z' : ℝ)
    (h : Stochastic g x y z) (h' : Stochastic g' x' y' z')
    (heq : population g x y z = population g' x' y' z') :
    g=g' ∧ x=x' ∧ y=y' ∧ z=z' := by
  sorry

/-- Theorem 4: complementary inheritance masses. -/
theorem balance (A B C D y : ℝ) (hy : y ≠ 1) (hy3 : y ≠ -3)
    (hp : polynomial (A+D) (B+C) y = 0) :
    mass C D y+mass B A y = 1 := by
  sorry

/-- Theorem 4: positive edge recovery and both contrast identities. -/
theorem pair_inverse (U V y : ℝ) (hU : 0 < U) (hV : 0 < V)
    (hy0 : 0 < y) (hy1 : y < 1) (hedge : 3*U*(1-y) < V*(y+3)) :
    0 < mass U V y ∧ 0 < edge U V y ∧ edge U V y < 1 ∧
    mass U V y*(y+3)*(1-edge U V y) = U ∧
    mass U V y*(1-y)*(edge U V y+3) = V := by
  sorry

/-- Theorem 4: constructive stochastic sufficiency. -/
theorem inverse_certificate (A B C D y : ℝ) (h : Certificate A B C D y) :
    Stochastic (mass C D y) (edge C D y) y (edge B A y) ∧
    ca (mass C D y) (edge C D y) y (edge B A y) = A ∧
    cb (mass C D y) (edge C D y) y (edge B A y) = B ∧
    cc (mass C D y) (edge C D y) y (edge B A y) = C ∧
    cd (mass C D y) (edge C D y) y (edge B A y) = D := by
  sorry

/-- Theorem 4: radical membership test implies the inverse certificate. -/
theorem image_test_certificate (A B C D : ℝ) (h : ImageTest A B C D) :
    Certificate A B C D (middleRoot (A+D) (B+C)) := by
  sorry

/-- Theorem 4: necessity of all image tests. -/
theorem forward_image_test (g x y z : ℝ) (h : Stochastic g x y z) :
    ImageTest (ca g x y z) (cb g x y z) (cc g x y z) (cd g x y z) := by
  sorry

/-- Theorem 4: complete stochastic-image equivalence. -/
theorem image_iff (A B C D : ℝ) :
    ImageTest A B C D ↔ ∃ g x y z, Stochastic g x y z ∧
      ca g x y z = A ∧ cb g x y z = B ∧ cc g x y z = C ∧ cd g x y z = D := by
  sorry

/-- Theorem 5: exhaustive twelve circular-order representatives. -/
theorem orders_complete (a b c d : Fin 5) (h : [0,a,b,c,d].Nodup) (hd : a < d) :
    ![0,a,b,c,d] ∈ orders := by
  sorry

/-- Theorem 5: strict negative certificate for every incorrect order. -/
theorem unique_order (A B C D : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (o : Order) (ho : o ∈ orders) :
    NonnegativeOrder (chart A B C D 0) o ↔ o = ![0,1,2,3,4] := by
  sorry

/-- Theorem 6: global one-half Lipschitz bound for the two collapsed parameters. -/
theorem collapsed_stability (y w y' w' e : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hy0' : 0 ≤ y') (hy1' : y' ≤ 1) (hw0' : 0 ≤ w') (hw1' : w' ≤ 1)
    (hS : |(1-y)*(3+w)-(1-y')*(3+w')| ≤ e)
    (hT : |(3+y)*(1-w)-(3+y')*(1-w')| ≤ e) :
    |y-y'| ≤ e/2 ∧ |w-w'| ≤ e/2 := by
  sorry

/-- Theorem 5: every rotation identifies the same hybrid component. -/
theorem rotated_zero (g x y z : ℝ) (hs : Stochastic g x y z) (h k : Fin 5) :
    contrasts (reorder (population g x y z) (fun i => i+h)) k = 0 ↔
      h+(![4,2,0,3,1] k) = 0 := by
  sorry

/-- Theorem 5: reversal exchanges parents and outer edges. -/
theorem parental_reversal (g x y z : ℝ) :
    reorder (population g x y z) ![0,4,3,2,1] = population (1-g) z y x := by
  sorry

end FiveCycleChallenge
