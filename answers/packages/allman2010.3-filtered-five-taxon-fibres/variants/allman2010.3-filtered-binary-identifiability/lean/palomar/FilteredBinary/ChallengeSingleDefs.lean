module

public import FilteredBinary.ChallengeDefs

@[expose] public section

noncomputable section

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
