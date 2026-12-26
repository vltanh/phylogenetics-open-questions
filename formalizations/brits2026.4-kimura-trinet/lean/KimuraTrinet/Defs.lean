module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace KimuraTrinet

/-- Nucleotide labels in the character convention of Kriebel, Section 2. -/
inductive State where
  | A | C | G | T
  deriving DecidableEq, Fintype

def xor : State → State → State
  | .A, x => x
  | x, .A => x
  | .C, .C => .A
  | .G, .G => .A
  | .T, .T => .A
  | .C, .G => .T
  | .G, .C => .T
  | .C, .T => .G
  | .T, .C => .G
  | .G, .T => .C
  | .T, .G => .C

def character {R : Type*} [CommRing R] (label observed : State) : R :=
  if label = .A ∨ observed = .A ∨ label = observed then 1 else -1

/-- Distinct edge vectors in Equations (6) and (9), including the suppressed edge. -/
inductive Edge where
  | k | u | v | s | t | rootPendant | alpha | beta
  deriving DecidableEq, Fintype

abbrev Quadratic := QuadraticAlgebra ℚ 71 0

def exactRoot : Quadratic := ⟨0, 1⟩

section Parameter
variable {R : Type*} [CommRing R] [Algebra ℚ R]

def k2p (s g : R) : State → R
  | .A => 1
  | .C => s
  | .G => g
  | .T => s

def edgeVector (η : R) : Edge → State → R
  | .k => k2p (algebraMap ℚ R (1/2)) (algebraMap ℚ R (1/2))
  | .u => k2p (algebraMap ℚ R (4/5)) (algebraMap ℚ R (19/30))
  | .v => k2p (algebraMap ℚ R (7/240)) (algebraMap ℚ R (239/360))
  | .s => k2p (algebraMap ℚ R (1/4)) (algebraMap ℚ R (1/2))
  | .t => k2p (algebraMap ℚ R (1/3)) (algebraMap ℚ R (1/27))
  | .rootPendant => k2p (algebraMap ℚ R (1/4)) (algebraMap ℚ R (1/4))
  | .alpha => k2p (algebraMap ℚ R (151/10224) * η) (algebraMap ℚ R (107/648))
  | .beta => k2p (algebraMap ℚ R (1/80) * η) (algebraMap ℚ R (31/240))

def inheritance : R := algebraMap ℚ R (1/2)

/-- The four literal parent switches of the theta core have the same weight. -/
def thetaCore (η : R) (y z : State) : R :=
  let f := edgeVector η
  let h := inheritance (R := R)
  (h * h) * (f .s y * f .s z * f .u (xor y z) +
    f .s y * f .t z * f .u y * f .v z +
    f .t y * f .s z * f .u z * f .v y +
    f .t y * f .t z * f .v (xor y z))

/-- Kriebel, equations (3), (6), (7) and Theorem 4. -/
def thetaFourier (η : R) (x y z : State) : R :=
  if x = xor y z then
    let f := edgeVector η
    f .rootPendant x * f .k y * f .k z * thetaCore η y z
  else 0

/-- Kriebel, equation (9). The second and third pendant vectors agree. -/
def starFourier (η : R) (x y z : State) : R :=
  if x = xor y z then
    let f := edgeVector η
    f .alpha x * f .beta y * f .beta z
  else 0

def pattern (fourier : State → State → State → R) (i j k : State) : R :=
  algebraMap ℚ R (1/64) *
    ∑ x : State, ∑ y : State, ∑ z : State,
      character x i * character y j * character z k * fourier x y z

def transition (η : R) (edge : Edge) (i j : State) : R :=
  algebraMap ℚ R (1/4) *
    ∑ x : State, character x (xor i j) * edgeVector η edge x

end Parameter

/-- Positive stochastic transitions with nontrivial Fourier parameters in the open unit interval. -/
def StrictK3PEdge (edge : Edge) : Prop :=
  edgeVector (Real.sqrt 71) edge .A = 1 ∧
    (∀ x, x ≠ .A → 0 < edgeVector (Real.sqrt 71) edge x ∧
      edgeVector (Real.sqrt 71) edge x < 1) ∧
    (∀ i j, 0 < transition (Real.sqrt 71) edge i j) ∧
    (∀ i, ∑ j : State, transition (Real.sqrt 71) edge i j = 1)

def StrictK2PEdge (edge : Edge) : Prop :=
  StrictK3PEdge edge ∧
    edgeVector (Real.sqrt 71) edge .C = edgeVector (Real.sqrt 71) edge .T

end KimuraTrinet
