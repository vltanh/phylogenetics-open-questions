module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Fin.VecNotation

/-! Theorem-free exact pseudocaterpillar contract. The finite coalescent table
is derived in checks/coalescent_map.py and independently checked by a partition
recursion in checks/verify_pseudo.py. No stochastic bridge is postulated here. -/
@[expose] public section
namespace CladeIdeal.Pseudo
open MvPolynomial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev P3 := MvPolynomial (Fin 3) ℚ
abbrev P10 := MvPolynomial (Fin 10) ℚ
abbrev P25 := MvPolynomial (Fin 25) ℚ

-- Clade order: AB, AC, BC, ABC, AD, BD, ABD, CD, ACD, BCD, ABCD, AE, BE, ABE, CE, ACE, BCE, ABCE, DE, ADE, BDE, ABDE, CDE, ACDE, BCDE
def probabilities : Fin 25 → P3 := ![
  (C (-1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (2/27 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1/9 : ℚ)) * (X 0) * (X 1) + (C (-1/9 : ℚ)) * (X 0) * (X 2) ^ 3 + (C (-2/3 : ℚ)) * (X 0) + 1,
  (C (1/90 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/18 : ℚ)) * (X 0) * (X 2) ^ 3 + (C (1/6 : ℚ)) * (X 0) * (X 2),
  (C (1/90 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/18 : ℚ)) * (X 0) * (X 2) ^ 3 + (C (1/6 : ℚ)) * (X 0) * (X 2),
  (C (-1/540 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/27 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (-1/6 : ℚ)) * (X 0) * (X 2) + (C (1/18 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (-1/6 : ℚ)) * (X 1) * (X 2) + (C (1/3 : ℚ)) * (X 2),
  (C (-1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/27 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (2/9 : ℚ)) * (X 0) * (X 1),
  (C (-1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/27 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (2/9 : ℚ)) * (X 0) * (X 1),
  (C (1/36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/6 : ℚ)) * (X 0) * (X 1) + (C (-1/9 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (1/3 : ℚ)) * (X 1),
  (C (1/90 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/18 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (1/6 : ℚ)) * (X 1) * (X 2),
  (C (-1/540 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1/15 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (-1/540 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1/15 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (-1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/6 : ℚ)) * (X 1) * (X 2),
  (C (-1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/27 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (2/9 : ℚ)) * (X 0) * (X 1),
  (C (-1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/27 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (2/9 : ℚ)) * (X 0) * (X 1),
  (C (1/36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/6 : ℚ)) * (X 0) * (X 1) + (C (-1/9 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (1/3 : ℚ)) * (X 1),
  (C (1/90 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/18 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (1/6 : ℚ)) * (X 1) * (X 2),
  (C (-1/540 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1/15 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (-1/540 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1/15 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (-1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/6 : ℚ)) * (X 1) * (X 2),
  (C (-1/54 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (2/27 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1/9 : ℚ)) * (X 0) * (X 1) + (C (-1/9 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (-2/3 : ℚ)) * (X 1) + 1,
  (C (1/36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/6 : ℚ)) * (X 0) * (X 1) + (C (-1/9 : ℚ)) * (X 0) * (X 2) ^ 3 + (C (1/3 : ℚ)) * (X 0),
  (C (1/36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/6 : ℚ)) * (X 0) * (X 1) + (C (-1/9 : ℚ)) * (X 0) * (X 2) ^ 3 + (C (1/3 : ℚ)) * (X 0),
  (C (-1/30 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (2/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/6 : ℚ)) * (X 0) * (X 2) ^ 3 + (C (-1/3 : ℚ)) * (X 0) * (X 2) + (C (1/6 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (-1/3 : ℚ)) * (X 1) * (X 2) + (C (-2/3 : ℚ)) * (X 2) + 1,
  (C (-1/540 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 6 + (C (-1/27 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/18 : ℚ)) * (X 0) * (X 2) ^ 3 + (C (-1/6 : ℚ)) * (X 0) * (X 2) + (C (-1/6 : ℚ)) * (X 1) * (X 2) + (C (1/3 : ℚ)) * (X 2),
  (C (-1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/6 : ℚ)) * (X 0) * (X 2),
  (C (-1/15 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1/6 : ℚ)) * (X 0) * (X 2)]

def normalCoordinates : Fin 10 → P3 := ![
  (X 0) + (X 1) + (C (-3 : ℚ)) * (X 2),
  (X 0) + (C (-1 : ℚ)) * (X 1),
  (X 0) * (X 2) + (X 1) * (X 2) + (C (4 : ℚ)) * (X 2),
  (X 0) * (X 1) + (C (-3 : ℚ)) * (X 2),
  (X 0) * (X 1) * (X 2) + (C (5 : ℚ)) * (X 2),
  (X 0) * (X 2) + (C (-1 : ℚ)) * (X 1) * (X 2),
  (X 0) * (X 1) * (X 2) ^ 3 + (C (-18 : ℚ)) * (X 2),
  (X 0) * (X 2) ^ 3,
  (X 1) * (X 2) ^ 3,
  (X 0) * (X 1) * (X 2) ^ 6]

def linearClades : Fin 25 → P10 := ![
  (C (-1/3 : ℚ)) * (X 0) + (C (-1/3 : ℚ)) * (X 1) + (C (-1/9 : ℚ)) * (X 3) + (C (2/27 : ℚ)) * (X 6) + (C (-1/9 : ℚ)) * (X 7) + (C (-1/54 : ℚ)) * (X 9) + 1,
  (C (1/12 : ℚ)) * (X 2) + (C (-1/15 : ℚ)) * (X 4) + (C (1/12 : ℚ)) * (X 5) + (C (1/18 : ℚ)) * (X 7) + (C (1/90 : ℚ)) * (X 9),
  (C (1/12 : ℚ)) * (X 2) + (C (-1/15 : ℚ)) * (X 4) + (C (1/12 : ℚ)) * (X 5) + (C (1/18 : ℚ)) * (X 7) + (C (1/90 : ℚ)) * (X 9),
  (C (-1/6 : ℚ)) * (X 2) + (C (1/15 : ℚ)) * (X 4) + (C (-1/27 : ℚ)) * (X 6) + (C (1/18 : ℚ)) * (X 8) + (C (-1/540 : ℚ)) * (X 9),
  (C (2/9 : ℚ)) * (X 3) + (C (-1/27 : ℚ)) * (X 6) + (C (-1/54 : ℚ)) * (X 9),
  (C (2/9 : ℚ)) * (X 3) + (C (-1/27 : ℚ)) * (X 6) + (C (-1/54 : ℚ)) * (X 9),
  (C (1/6 : ℚ)) * (X 0) + (C (-1/6 : ℚ)) * (X 1) + (C (-1/6 : ℚ)) * (X 3) + (C (-1/9 : ℚ)) * (X 8) + (C (1/36 : ℚ)) * (X 9),
  (C (1/12 : ℚ)) * (X 2) + (C (-1/15 : ℚ)) * (X 4) + (C (-1/12 : ℚ)) * (X 5) + (C (1/18 : ℚ)) * (X 8) + (C (1/90 : ℚ)) * (X 9),
  (C (1/15 : ℚ)) * (X 4) + (C (1/54 : ℚ)) * (X 6) + (C (-1/540 : ℚ)) * (X 9),
  (C (1/15 : ℚ)) * (X 4) + (C (1/54 : ℚ)) * (X 6) + (C (-1/540 : ℚ)) * (X 9),
  (C (1/12 : ℚ)) * (X 2) + (C (-1/15 : ℚ)) * (X 4) + (C (-1/12 : ℚ)) * (X 5),
  (C (2/9 : ℚ)) * (X 3) + (C (-1/27 : ℚ)) * (X 6) + (C (-1/54 : ℚ)) * (X 9),
  (C (2/9 : ℚ)) * (X 3) + (C (-1/27 : ℚ)) * (X 6) + (C (-1/54 : ℚ)) * (X 9),
  (C (1/6 : ℚ)) * (X 0) + (C (-1/6 : ℚ)) * (X 1) + (C (-1/6 : ℚ)) * (X 3) + (C (-1/9 : ℚ)) * (X 8) + (C (1/36 : ℚ)) * (X 9),
  (C (1/12 : ℚ)) * (X 2) + (C (-1/15 : ℚ)) * (X 4) + (C (-1/12 : ℚ)) * (X 5) + (C (1/18 : ℚ)) * (X 8) + (C (1/90 : ℚ)) * (X 9),
  (C (1/15 : ℚ)) * (X 4) + (C (1/54 : ℚ)) * (X 6) + (C (-1/540 : ℚ)) * (X 9),
  (C (1/15 : ℚ)) * (X 4) + (C (1/54 : ℚ)) * (X 6) + (C (-1/540 : ℚ)) * (X 9),
  (C (1/12 : ℚ)) * (X 2) + (C (-1/15 : ℚ)) * (X 4) + (C (-1/12 : ℚ)) * (X 5),
  (C (-1/3 : ℚ)) * (X 0) + (C (1/3 : ℚ)) * (X 1) + (C (-1/9 : ℚ)) * (X 3) + (C (2/27 : ℚ)) * (X 6) + (C (-1/9 : ℚ)) * (X 8) + (C (-1/54 : ℚ)) * (X 9) + 1,
  (C (1/6 : ℚ)) * (X 0) + (C (1/6 : ℚ)) * (X 1) + (C (-1/6 : ℚ)) * (X 3) + (C (-1/9 : ℚ)) * (X 7) + (C (1/36 : ℚ)) * (X 9),
  (C (1/6 : ℚ)) * (X 0) + (C (1/6 : ℚ)) * (X 1) + (C (-1/6 : ℚ)) * (X 3) + (C (-1/9 : ℚ)) * (X 7) + (C (1/36 : ℚ)) * (X 9),
  (C (-1/3 : ℚ)) * (X 2) + (C (2/15 : ℚ)) * (X 4) + (C (1/6 : ℚ)) * (X 7) + (C (1/6 : ℚ)) * (X 8) + (C (-1/30 : ℚ)) * (X 9) + 1,
  (C (-1/6 : ℚ)) * (X 2) + (C (1/15 : ℚ)) * (X 4) + (C (-1/27 : ℚ)) * (X 6) + (C (1/18 : ℚ)) * (X 7) + (C (-1/540 : ℚ)) * (X 9),
  (C (1/12 : ℚ)) * (X 2) + (C (-1/15 : ℚ)) * (X 4) + (C (1/12 : ℚ)) * (X 5),
  (C (1/12 : ℚ)) * (X 2) + (C (-1/15 : ℚ)) * (X 4) + (C (1/12 : ℚ)) * (X 5)]

def affineCoordinates : Fin 10 → P25 := ![
  (C (-5/2 : ℚ)) * (X 0) + (C (-9 : ℚ)) * (X 1) + (C (-9 : ℚ)) * (X 3) + (C (-6 : ℚ)) * (X 4) + (C (-5/2 : ℚ)) * (X 6) + (C (-3/2 : ℚ)) * (X 7) + (C (-9 : ℚ)) * (X 8) + (C (-15/2 : ℚ)) * (X 10) + (C (-11/4 : ℚ)) * (X 18) + (C (-2 : ℚ)) * (X 19) + (C (21/4 : ℚ)),
  (C (-1 : ℚ)) * (X 0) + (C (-1 : ℚ)) * (X 6) + (X 18) + (X 19),
  (C (3 : ℚ)) * (X 0) + (C (18 : ℚ)) * (X 1) + (C (12 : ℚ)) * (X 3) + (C (6 : ℚ)) * (X 4) + (C (-12 : ℚ)) * (X 7) + (C (24 : ℚ)) * (X 8) + (C (30 : ℚ)) * (X 10) + (C (6 : ℚ)) * (X 19) + (C (-3 : ℚ)),
  (C (-3/2 : ℚ)) * (X 0) + (C (-9 : ℚ)) * (X 1) + (C (-9 : ℚ)) * (X 3) + (C (3 : ℚ)) * (X 4) + (C (3/2 : ℚ)) * (X 6) + (C (27/2 : ℚ)) * (X 7) + (C (-9 : ℚ)) * (X 8) + (C (-45/2 : ℚ)) * (X 10) + (C (3/4 : ℚ)) * (X 18) + (C (-3 : ℚ)) * (X 19) + (C (3/4 : ℚ)),
  (C (5/2 : ℚ)) * (X 0) + (C (15 : ℚ)) * (X 1) + (C (15 : ℚ)) * (X 3) + (C (15/2 : ℚ)) * (X 4) + (C (5/2 : ℚ)) * (X 6) + (C (-15/2 : ℚ)) * (X 7) + (C (30 : ℚ)) * (X 8) + (C (45/2 : ℚ)) * (X 10) + (C (5/4 : ℚ)) * (X 18) + (C (5 : ℚ)) * (X 19) + (C (-15/4 : ℚ)),
  (X 0) + (C (6 : ℚ)) * (X 1) + (C (-2 : ℚ)) * (X 6) + (C (-6 : ℚ)) * (X 7) + (C (-1 : ℚ)) * (X 18) + (C (2 : ℚ)) * (X 19),
  (C (-9 : ℚ)) * (X 0) + (C (-54 : ℚ)) * (X 1) + (C (-54 : ℚ)) * (X 3) + (C (-24 : ℚ)) * (X 4) + (C (-6 : ℚ)) * (X 6) + (C (36 : ℚ)) * (X 7) + (C (-54 : ℚ)) * (X 8) + (C (-90 : ℚ)) * (X 10) + (C (-3 : ℚ)) * (X 18) + (C (-18 : ℚ)) * (X 19) + (C (12 : ℚ)),
  (C (-3 : ℚ)) * (X 0) + (C (-6 : ℚ)) * (X 4) + (C (-6 : ℚ)) * (X 19) + (C (3 : ℚ)),
  (C (-6 : ℚ)) * (X 4) + (C (-6 : ℚ)) * (X 6) + (C (-3 : ℚ)) * (X 18) + (C (3 : ℚ)),
  (C (30 : ℚ)) * (X 4) + (C (30 : ℚ)) * (X 6) + (C (90 : ℚ)) * (X 7) + (C (-90 : ℚ)) * (X 10) + (C (15 : ℚ)) * (X 18) + (C (-15 : ℚ))]

def cladeParam : P25 →ₐ[ℚ] P3 := aeval probabilities
def normalParam : P10 →ₐ[ℚ] P3 := aeval normalCoordinates
def linearMap : P25 →ₐ[ℚ] P10 := aeval linearClades
def coordinateMap : P10 →ₐ[ℚ] P25 := aeval affineCoordinates

/-- The explicit cubic inverse, in the order (u,r,b,e,f,d,g,h,i,j). -/
def zPolynomial : P10 := C (1 / 810 : ℚ) *
  ((X 0 + 16) * ((X 0)^2 - (X 1)^2 - 4 * X 3)
   + 3 * X 4 * ((X 0)^2 + 8 * X 0 + 12)
   - 3 * X 2 * (3 * X 2 + X 3 * X 0 + 4 * X 3 - 3 * X 4 + 2 * X 0 + 4)
   - 3 * X 5 * X 1 + 27 * (X 7 + X 8 - X 6))

def xPolynomial : P10 := C (1 / 2 : ℚ) * (X 0 + X 1 + 3 * zPolynomial)
def yPolynomial : P10 := C (1 / 2 : ℚ) * (X 0 - X 1 + 3 * zPolynomial)
def parameterSection : P3 →ₐ[ℚ] P10 := aeval ![xPolynomial, yPolynomial, zPolynomial]

/-- Replace g by zPolynomial. Its coefficient of g is the nonzero constant -1/30. -/
def chart : P10 →ₐ[ℚ] P10 :=
  aeval ![X 0, X 1, X 2, X 3, X 4, X 5, zPolynomial, X 7, X 8, X 9]
def inverseG : P10 := 30 * (zPolynomial + C (1 / 30 : ℚ) * X 6 - X 6)
def unchart : P10 →ₐ[ℚ] P10 :=
  aeval ![X 0, X 1, X 2, X 3, X 4, X 5, inverseG, X 7, X 8, X 9]

/-- Here coordinate 6 is z, rather than g. -/
def graphCoordinates : Fin 10 → P3 := ![
  X 0 + X 1 - 3 * X 2, X 0 - X 1,
  (X 0 + X 1 + 4) * X 2, X 0 * X 1 - 3 * X 2,
  (X 0 * X 1 + 5) * X 2, (X 0 - X 1) * X 2, X 2,
  X 0 * (X 2)^3, X 1 * (X 2)^3, X 0 * X 1 * (X 2)^6]
def graphParam : P10 →ₐ[ℚ] P3 := aeval graphCoordinates
def graphSection : P3 →ₐ[ℚ] P10 :=
  aeval ![C (1 / 2 : ℚ) * (X 0 + X 1 + 3 * X 6),
           C (1 / 2 : ℚ) * (X 0 - X 1 + 3 * X 6), X 6]

/-- Seven graph equations: five quadratic and two quartic. -/
def graphGenerators : Fin 7 → P10 := ![
  X 2 - (X 0 + 3 * X 6 + 4) * X 6,
  X 3 - (C (1 / 4 : ℚ) * ((X 0 + 3 * X 6)^2 - (X 1)^2) - 3 * X 6),
  X 4 - (X 3 + 3 * X 6 + 5) * X 6,
  X 5 - X 1 * X 6,
  X 7 - C (1 / 2 : ℚ) * (X 0 + X 1 + 3 * X 6) * (X 6)^3,
  X 8 - C (1 / 2 : ℚ) * (X 0 - X 1 + 3 * X 6) * (X 6)^3,
  X 9 - X 7 * X 8]
def graphIdeal : Ideal P10 := Ideal.span (Set.range graphGenerators)
def normalGenerators (i : Fin 7) : P10 := chart (graphGenerators i)
def normalIdeal : Ideal P10 := Ideal.span (Set.range normalGenerators)

def linearResiduals (i : Fin 25) : P25 := X i - coordinateMap (linearMap (X i))
def cladeIdeal : Ideal P25 :=
  Ideal.span (Set.range linearResiduals ∪ Set.range (fun i => coordinateMap (normalGenerators i)))
def AdmissibleInvariant (f : P25) : Prop :=
  ∀ t : Fin 3 → ℚ, (∀ i, t i ∈ Set.Ioo 0 1) → eval t (cladeParam f) = 0

end
end CladeIdeal.Pseudo
