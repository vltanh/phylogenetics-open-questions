module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ext

@[expose] public section

noncomputable section

namespace FilteredBinary

/-- Edge fidelities on the five-leaf tree with cherries {1,2},{4,5}.
The two edges of each cherry have equal fidelity. -/
@[ext] structure Edges where
  a : ℝ
  c : ℝ
  d : ℝ
  u : ℝ
  v : ℝ

/-- Strictly positive finite branch lengths correspond to fidelities in (0,1). -/
def ValidEdges (e : Edges) : Prop :=
  0 < e.a ∧ e.a < 1 ∧ 0 < e.c ∧ e.c < 1 ∧
  0 < e.d ∧ e.d < 1 ∧ 0 < e.u ∧ e.u < 1 ∧ 0 < e.v ∧ e.v < 1

/-- Binary symmetric transition probability. -/
def transition (z : ℝ) (i j : Bool) : ℝ := if i = j then (1 + z) / 2 else (1 - z) / 2

/-- Actual Markov-tree joint probability, summing the three hidden states. -/
def mass (e : Edges) (i j k l m : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ h : Bool, transition e.c h k *
    (∑ g : Bool, transition e.u h g * transition e.a g i * transition e.a g j) *
    (∑ f : Bool, transition e.v h f * transition e.d f l * transition e.d f m)

/-- Minority-state pairs, in the order 12,13,14,15,23,24,25,34,35,45. -/
def pairMass (e : Edges) : Fin 10 → ℝ :=
  ![mass e true true false false false,
    mass e true false true false false,
    mass e true false false true false,
    mass e true false false false true,
    mass e false true true false false,
    mass e false true false true false,
    mass e false true false false true,
    mass e false false true true false,
    mass e false false true false true,
    mass e false false false true true]

/-- Distribution on informative patterns pooled with their state complements. -/
def observation (e : Edges) (i : Fin 10) : ℝ :=
  pairMass e i / ∑ j : Fin 10, pairMass e j

@[ext] structure Coordinates where
  x : ℝ
  y : ℝ
  A : ℝ
  B : ℝ
  C : ℝ

def coordinates (e : Edges) : Coordinates :=
  ⟨e.a ^ 2, e.d ^ 2, e.a * e.u * e.c, e.a * e.u * e.v * e.d, e.c * e.v * e.d⟩

/-- Exactly the coordinate domain corresponding to positive finite edge lengths. -/
def Admissible (q : Coordinates) : Prop :=
  0 < q.x ∧ q.x < 1 ∧ 0 < q.y ∧ q.y < 1 ∧
  0 < q.A ∧ 0 < q.B ∧ 0 < q.C ∧
  q.A * q.C < q.B ∧ q.A * q.B < q.x * q.C ∧ q.B * q.C < q.y * q.A

noncomputable def realize (q : Coordinates) : Edges :=
  ⟨Real.sqrt q.x, Real.sqrt (q.A * q.C / q.B), Real.sqrt q.y,
   Real.sqrt (q.A * q.B / (q.x * q.C)), Real.sqrt (q.B * q.C / (q.y * q.A))⟩

def leftWeight (q : Coordinates) : ℝ :=
  (1 + q.x) * (1 + q.y) - 2 * q.A * (1 + q.y) + 2 * q.C * (1 + q.x) - 4 * q.B

def rightWeight (q : Coordinates) : ℝ :=
  (1 + q.x) * (1 + q.y) + 2 * q.A * (1 + q.y) - 2 * q.C * (1 + q.x) - 4 * q.B

def crossWeight (q : Coordinates) : ℝ := (1 - q.x) * (1 - q.y)
def leftMiddleWeight (q : Coordinates) : ℝ := (1 - q.x) * (1 + q.y - 2 * q.C)
def rightMiddleWeight (q : Coordinates) : ℝ := (1 - q.y) * (1 + q.x - 2 * q.A)

def weight (q : Coordinates) : Fin 10 → ℝ :=
  ![leftWeight q, leftMiddleWeight q, crossWeight q, crossWeight q,
    leftMiddleWeight q, crossWeight q, crossWeight q,
    rightMiddleWeight q, rightMiddleWeight q, rightWeight q]

def coordinateObservation (q : Coordinates) (i : Fin 10) : ℝ :=
  weight q i / ∑ j : Fin 10, weight q j

def X (q : Coordinates) : ℝ := (1 + q.x) / (1 - q.x)
def Y (q : Coordinates) : ℝ := (1 + q.y) / (1 - q.y)
def r (q : Coordinates) : ℝ := leftMiddleWeight q / crossWeight q
def s (q : Coordinates) : ℝ := rightMiddleWeight q / crossWeight q
def t (q : Coordinates) : ℝ := (leftWeight q + rightWeight q) / (2 * crossWeight q)
def h (q : Coordinates) : ℝ := (leftWeight q - rightWeight q) / (2 * crossWeight q)

def fiberY (q : Coordinates) (z : ℝ) : ℝ := (h q + r q * z) / s q

def chart (R S T z w : ℝ) : Coordinates :=
  ⟨(z - 1) / (z + 1), (w - 1) / (w + 1),
   (z - S) / (z + 1), (z * w - T) / ((z + 1) * (w + 1)),
   (w - R) / (w + 1)⟩

def fiber (q : Coordinates) (z : ℝ) : Coordinates :=
  chart (r q) (s q) (t q) z (fiberY q z)

/-- The unrestricted seven-edge positive binary symmetric model on the same topology. -/
@[ext] structure GenericEdges where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  u : ℝ
  v : ℝ

def ValidGenericEdges (p : GenericEdges) : Prop :=
  0 < p.a ∧ p.a < 1 ∧ 0 < p.b ∧ p.b < 1 ∧ 0 < p.c ∧ p.c < 1 ∧
  0 < p.d ∧ p.d < 1 ∧ 0 < p.e ∧ p.e < 1 ∧
  0 < p.u ∧ p.u < 1 ∧ 0 < p.v ∧ p.v < 1

def genericMass (p : GenericEdges) (i j k l m : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ h : Bool, transition p.c h k *
    (∑ g : Bool, transition p.u h g * transition p.a g i * transition p.b g j) *
    (∑ f : Bool, transition p.v h f * transition p.d f l * transition p.e f m)

def genericPairMass (p : GenericEdges) : Fin 10 → ℝ :=
  ![genericMass p true true false false false,
    genericMass p true false true false false,
    genericMass p true false false true false,
    genericMass p true false false false true,
    genericMass p false true true false false,
    genericMass p false true false true false,
    genericMass p false true false false true,
    genericMass p false false true true false,
    genericMass p false false true false true,
    genericMass p false false false true true]

def genericObservation (p : GenericEdges) (i : Fin 10) : ℝ :=
  genericPairMass p i / ∑ j : Fin 10, genericPairMass p j

def embed (p : Edges) : GenericEdges := ⟨p.a, p.a, p.c, p.d, p.d, p.u, p.v⟩

end FilteredBinary
namespace FilteredBinary

/-- Identifiability against every positive seven-edge parameter on the fixed topology. -/
def Identifiable (p : GenericEdges) : Prop :=
  ∀ q : GenericEdges, ValidGenericEdges q →
    genericObservation q = genericObservation p → q = p

namespace Single

/-- Product coordinates on the left-equal stratum; one compatibility equation remains. -/
@[ext] structure Coordinates where
  x : ℝ
  y : ℝ
  A : ℝ
  B : ℝ
  E : ℝ
  C : ℝ
  F : ℝ

def coordinates (p : GenericEdges) : Coordinates :=
  ⟨p.a^2, p.d*p.e, p.a*p.u*p.c, p.a*p.u*p.v*p.d,
    p.a*p.u*p.v*p.e, p.c*p.v*p.d, p.c*p.v*p.e⟩

structure Interior (q : Coordinates) : Prop where
  x_pos : 0 < q.x
  x_lt_one : q.x < 1
  y_pos : 0 < q.y
  y_lt_one : q.y < 1
  A_pos : 0 < q.A
  B_pos : 0 < q.B
  E_pos : 0 < q.E
  C_pos : 0 < q.C
  F_pos : 0 < q.F
  c_lt : q.A*q.C < q.B
  u_lt : q.A*q.B < q.x*q.C
  v_lt : q.B*q.F < q.y*q.A
  d_lt : q.y*q.C < q.F
  e_lt : q.y*q.F < q.C

def Compatible (q : Coordinates) : Prop := q.B*q.F = q.E*q.C
def Admissible (q : Coordinates) : Prop := Interior q ∧ Compatible q

def realize (q : Coordinates) : GenericEdges :=
  ⟨Real.sqrt q.x, Real.sqrt q.x, Real.sqrt (q.A*q.C/q.B),
    Real.sqrt (q.y*q.C/q.F), Real.sqrt (q.y*q.F/q.C),
    Real.sqrt (q.A*q.B/(q.x*q.C)), Real.sqrt (q.B*q.F/(q.y*q.A))⟩

def leftWeight (q : Coordinates) : ℝ :=
  (1+q.x)*(1+q.y)-2*q.A*(1+q.y)+(q.C+q.F)*(1+q.x)-2*(q.B+q.E)

def rightWeight (q : Coordinates) : ℝ :=
  (1+q.x)*(1+q.y)+2*q.A*(1+q.y)-(q.C+q.F)*(1+q.x)-2*(q.B+q.E)

def leftMiddleWeight (q : Coordinates) : ℝ := (1-q.x)*(1+q.y-q.C-q.F)
def crossMinusWeight (q : Coordinates) : ℝ := (1-q.x)*(1-q.y-q.C+q.F)
def crossPlusWeight (q : Coordinates) : ℝ := (1-q.x)*(1-q.y+q.C-q.F)

def rightMinusWeight (q : Coordinates) : ℝ :=
  (1+q.x)*(1-q.y)-2*q.A*(1-q.y)+(1+q.x)*(q.C-q.F)-2*(q.B-q.E)

def rightPlusWeight (q : Coordinates) : ℝ :=
  (1+q.x)*(1-q.y)-2*q.A*(1-q.y)-(1+q.x)*(q.C-q.F)+2*(q.B-q.E)

def weight (q : Coordinates) : Fin 10 → ℝ :=
  ![leftWeight q, leftMiddleWeight q, crossMinusWeight q, crossPlusWeight q,
    leftMiddleWeight q, crossMinusWeight q, crossPlusWeight q,
    rightMinusWeight q, rightPlusWeight q, rightWeight q]

def coordinateObservation (q : Coordinates) (i : Fin 10) : ℝ :=
  weight q i / ∑ j : Fin 10, weight q j

def base (q : Coordinates) : ℝ := (1-q.x)*(1-q.y)
def r (q : Coordinates) : ℝ := leftMiddleWeight q / base q
def s (q : Coordinates) : ℝ := (rightMinusWeight q+rightPlusWeight q)/(2*base q)
def t (q : Coordinates) : ℝ := (leftWeight q+rightWeight q)/(2*base q)
def h (q : Coordinates) : ℝ := (leftWeight q-rightWeight q)/(2*base q)
def delta (q : Coordinates) : ℝ := (crossPlusWeight q-crossMinusWeight q)/(2*base q)
def k (q : Coordinates) : ℝ := (rightMinusWeight q-rightPlusWeight q)/(2*base q)
def determinant (q : Coordinates) : ℝ := k q+delta q*s q
def X (q : Coordinates) : ℝ := (1+q.x)/(1-q.x)
def Y (q : Coordinates) : ℝ := (1+q.y)/(1-q.y)
def fiberY (q : Coordinates) (z : ℝ) : ℝ := (h q+r q*z)/s q

def chart (R S T D K z w : ℝ) : Coordinates :=
  ⟨(z-1)/(z+1), (w-1)/(w+1), (z-S)/(z+1),
    (z*w-T+D*z-K)/((z+1)*(w+1)),
    (z*w-T-D*z+K)/((z+1)*(w+1)),
    (w-R+D)/(w+1), (w-R-D)/(w+1)⟩

def fiber (q : Coordinates) (z : ℝ) : Coordinates :=
  chart (r q) (s q) (t q) (delta q) (k q) z (fiberY q z)

end Single
end FilteredBinary

namespace FilteredBinaryChallenge

open FilteredBinary

theorem pairMass_formula (e : Edges) (i : Fin 10) :
    pairMass e i = weight (coordinates e) i / 32 := by
  sorry

theorem exact_fiber (q q' : Coordinates) (hq : Admissible q) (hq' : Admissible q') :
    coordinateObservation q' = coordinateObservation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY q z ∧ q' = fiber q z := by
  sorry

theorem fiber_admissible_iff (q : Coordinates) (hq : Admissible q) (z : ℝ)
    (hz : 1 < z) (hw : 1 < fiberY q z) :
    Admissible (fiber q z) ↔
      s q < z ∧ r q < fiberY q z ∧
      r q*s q+t q < r q*z+s q*fiberY q z ∧
      s q*t q+fiberY q z-r q < (t q+h q)*z ∧
      r q*t q+z-s q < (t q-h q)*fiberY q z := by
  sorry

theorem positive_dimensional_fiber (e : Edges) (he : ValidEdges e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - X (coordinates e)| < ε →
      ValidEdges (realize (fiber (coordinates e) z)) ∧
      observation (realize (fiber (coordinates e) z)) = observation e ∧
      (z ≠ X (coordinates e) → realize (fiber (coordinates e) z) ≠ e) := by
  sorry

theorem generic_exact_fiber (q : Edges) (hq : ValidEdges q)
    (p : GenericEdges) (hp : ValidGenericEdges p) :
    genericObservation p = observation q ↔
      ∃ z : ℝ, 1 < z ∧ 1 < fiberY (coordinates q) z ∧
        Admissible (fiber (coordinates q) z) ∧
        p = embed (realize (fiber (coordinates q) z)) := by
  sorry

theorem single_pairMass_formula (p : GenericEdges) (hl : p.a = p.b) (i : Fin 10) :
    genericPairMass p i = Single.weight (Single.coordinates p) i / 32 := by
  sorry

theorem single_recover_X (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q ≠ 0) :
    Single.X q = (Single.s q * (Single.k q * Single.r q + Single.delta q * Single.t q) -
      Single.k q * Single.h q) / (Single.r q * Single.determinant q) := by
  sorry

theorem single_generic_exact_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a = p.b) (q : GenericEdges) (hq : ValidGenericEdges q) :
    genericObservation q = genericObservation p ↔
      ∃ z : ℝ, 1 < z ∧ 1 < Single.fiberY (Single.coordinates p) z ∧
        Single.Admissible (Single.fiber (Single.coordinates p) z) ∧
        q = Single.realize (Single.fiber (Single.coordinates p) z) := by
  sorry

theorem single_positive_dimensional_fiber (p : GenericEdges) (hp : ValidGenericEdges p)
    (hl : p.a = p.b) (hd : Single.determinant (Single.coordinates p) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, |z - Single.X (Single.coordinates p)| < ε →
      ValidGenericEdges (Single.realize (Single.fiber (Single.coordinates p) z)) ∧
      genericObservation (Single.realize (Single.fiber (Single.coordinates p) z)) = genericObservation p ∧
      (z ≠ Single.X (Single.coordinates p) → Single.realize (Single.fiber (Single.coordinates p) z) ≠ p) := by
  sorry

theorem cherry_exception_classification (p : GenericEdges) (hp : ValidGenericEdges p)
    (heq : p.a = p.b ∨ p.d = p.e) :
    Identifiable p ↔
      (p.a = p.b ∧ p.d ≠ p.e ∧ p.a*p.u*(1+p.c^2) ≠ p.c*(1+p.a^2)) ∨
      (p.d = p.e ∧ p.a ≠ p.b ∧ p.d*p.v*(1+p.c^2) ≠ p.c*(1+p.d^2)) := by
  sorry

theorem single_fiber_admissible_iff_affine (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q = 0) (z : ℝ) :
    (Single.Admissible (Single.fiber q z) ∧ 1 < z ∧ 1 < Single.fiberY q z) ↔
      ∀ i : Fin 10, 0 <
        (![z-1, Single.fiberY q z-1, z-Single.s q,
          Single.fiberY q z-Single.r q+Single.delta q,
          Single.fiberY q z-Single.r q-Single.delta q,
          Single.r q*z+Single.s q*Single.fiberY q z-Single.r q*Single.s q-
            Single.t q-Single.k q+Single.s q*Single.delta q,
          (Single.t q+Single.h q+Single.k q+Single.s q*Single.delta q)*z-
            Single.s q*(Single.t q+Single.k q)-Single.fiberY q z+Single.r q-Single.delta q,
          (Single.t q+Single.k q-Single.h q)*Single.fiberY q z+
            (Single.delta q*(Single.r q+Single.delta q)-1)*z+Single.s q-
            (Single.r q+Single.delta q)*(Single.t q+Single.k q),
          (1-Single.delta q)*Single.fiberY q z-Single.r q,
          (1+Single.delta q)*Single.fiberY q z-Single.r q] : Fin 10 → ℝ) i := by
  sorry

theorem single_fiber_domain_interpolation (q : Single.Coordinates) (hq : Single.Admissible q)
    (hd : Single.determinant q = 0) (a b θ : ℝ)
    (ha : Single.Admissible (Single.fiber q a) ∧ 1 < a ∧ 1 < Single.fiberY q a)
    (hb : Single.Admissible (Single.fiber q b) ∧ 1 < b ∧ 1 < Single.fiberY q b)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Single.Admissible (Single.fiber q ((1-θ)*a+θ*b)) ∧
      1 < (1-θ)*a+θ*b ∧ 1 < Single.fiberY q ((1-θ)*a+θ*b) := by
  sorry


end FilteredBinaryChallenge
