module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

/-! Independent statements for the exact caterpillar clade parametrization.
The stochastic derivation of the table is provided separately in the paper and
exact rational checks. The challenge contains intentional statement-only holes. -/
@[expose] public section
namespace CladeIdeal
open MvPolynomial
noncomputable section
-- BEGIN EXACT DEFINITIONS
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev P3 := MvPolynomial (Fin 3) ℚ
abbrev P12 := MvPolynomial (Fin 12) ℚ
abbrev P25 := MvPolynomial (Fin 25) ℚ

-- Clade order: AB, AC, BC, ABC, AD, BD, ABD, CD, ACD, BCD, ABCD, AE, BE, ABE, CE, ACE, BCE, ABCE, DE, ADE, BDE, ABDE, CDE, ACDE, BCDE
def probabilities : Fin 25 → P3 := ![
  (C (-1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 27 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 9 : ℚ)) * (X 0) * (X 1) ^ 3 + (C (-2 / 3 : ℚ)) * (X 0) + 1,
  (C (-1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 27 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 9 : ℚ)) * (X 0) * (X 1) ^ 3 + (C (1 / 3 : ℚ)) * (X 0),
  (C (-1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 27 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 9 : ℚ)) * (X 0) * (X 1) ^ 3 + (C (1 / 3 : ℚ)) * (X 0),
  (C (1 / 36 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 18 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 6 : ℚ)) * (X 0) * (X 1) ^ 3 + (C (-1 / 18 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1 / 3 : ℚ)) * (X 0) * (X 1) + (C (-1 / 9 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (-2 / 3 : ℚ)) * (X 1) + 1,
  (C (-1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 18 : ℚ)) * (X 0) * (X 1) ^ 3 + (C (-1 / 18 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1 / 6 : ℚ)) * (X 0) * (X 1),
  (C (-1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 18 : ℚ)) * (X 0) * (X 1) ^ 3 + (C (-1 / 18 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1 / 6 : ℚ)) * (X 0) * (X 1),
  (C (1 / 36 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 18 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 18 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1 / 6 : ℚ)) * (X 0) * (X 1) + (C (-1 / 9 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (1 / 3 : ℚ)) * (X 1),
  (C (-1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 18 : ℚ)) * (X 0) * (X 1) ^ 3 + (C (1 / 18 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1 / 6 : ℚ)) * (X 0) * (X 1) + (C (-1 / 9 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (1 / 3 : ℚ)) * (X 1),
  (C (1 / 36 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 18 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 18 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1 / 6 : ℚ)) * (X 0) * (X 1),
  (C (1 / 36 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 18 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 18 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1 / 6 : ℚ)) * (X 0) * (X 1),
  (C (-1 / 30 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 12 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 30 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1 / 6 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1 / 6 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (-1 / 3 : ℚ)) * (X 1) * (X 2) + (C (-2 / 3 : ℚ)) * (X 2) + 1,
  (C (1 / 90 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 36 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (1 / 90 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 36 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (-1 / 540 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 108 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (-1 / 36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1 / 18 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (1 / 6 : ℚ)) * (X 1) * (X 2),
  (C (1 / 90 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 36 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (-1 / 36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1 / 18 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (1 / 6 : ℚ)) * (X 1) * (X 2),
  (C (-1 / 540 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 108 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (-1 / 540 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 108 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (-1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (-1 / 6 : ℚ)) * (X 1) * (X 2) + (C (1 / 3 : ℚ)) * (X 2),
  (C (1 / 90 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (-1 / 36 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 36 : ℚ)) * (X 0) * (X 1) * (X 2) ^ 3 + (C (-1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1 / 18 : ℚ)) * (X 1) * (X 2) ^ 3 + (C (-1 / 6 : ℚ)) * (X 1) * (X 2) + (C (1 / 3 : ℚ)) * (X 2),
  (C (-1 / 540 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (-1 / 540 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (-1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1 / 6 : ℚ)) * (X 1) * (X 2),
  (C (-1 / 540 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 6 + (C (1 / 54 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) ^ 3 + (C (-1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (-1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2) + (C (1 / 6 : ℚ)) * (X 1) * (X 2),
  (C (1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2),
  (C (1 / 60 : ℚ)) * (X 0) * (X 1) ^ 3 * (X 2) + (C (1 / 12 : ℚ)) * (X 0) * (X 1) * (X 2)]

def monomials : Fin 12 → P3 := ![
  (X 2),
  (X 1),
  (X 1) * (X 2),
  (X 1) * (X 2) ^ 3,
  (X 0),
  (X 0) * (X 1),
  (X 0) * (X 1) * (X 2),
  (X 0) * (X 1) * (X 2) ^ 3,
  (X 0) * (X 1) ^ 3,
  (X 0) * (X 1) ^ 3 * (X 2),
  (X 0) * (X 1) ^ 3 * (X 2) ^ 3,
  (X 0) * (X 1) ^ 3 * (X 2) ^ 6]

def linearClades : Fin 25 → P12 := ![
  1 + (C (-2 / 3 : ℚ)) * (X 4) + (C (-1 / 9 : ℚ)) * (X 8) + (C (-1 / 27 : ℚ)) * (X 10) + (C (-1 / 54 : ℚ)) * (X 11),
  (C (1 / 3 : ℚ)) * (X 4) + (C (-1 / 9 : ℚ)) * (X 8) + (C (-1 / 27 : ℚ)) * (X 10) + (C (-1 / 54 : ℚ)) * (X 11),
  (C (1 / 3 : ℚ)) * (X 4) + (C (-1 / 9 : ℚ)) * (X 8) + (C (-1 / 27 : ℚ)) * (X 10) + (C (-1 / 54 : ℚ)) * (X 11),
  1 + (C (-2 / 3 : ℚ)) * (X 1) + (C (-1 / 9 : ℚ)) * (X 3) + (C (-1 / 3 : ℚ)) * (X 5) + (C (-1 / 18 : ℚ)) * (X 7) + (C (1 / 6 : ℚ)) * (X 8) + (C (1 / 18 : ℚ)) * (X 10) + (C (1 / 36 : ℚ)) * (X 11),
  (C (1 / 6 : ℚ)) * (X 5) + (C (-1 / 18 : ℚ)) * (X 7) + (C (1 / 18 : ℚ)) * (X 8) + (C (1 / 54 : ℚ)) * (X 10) + (C (-1 / 54 : ℚ)) * (X 11),
  (C (1 / 6 : ℚ)) * (X 5) + (C (-1 / 18 : ℚ)) * (X 7) + (C (1 / 18 : ℚ)) * (X 8) + (C (1 / 54 : ℚ)) * (X 10) + (C (-1 / 54 : ℚ)) * (X 11),
  (C (1 / 3 : ℚ)) * (X 1) + (C (-1 / 9 : ℚ)) * (X 3) + (C (-1 / 6 : ℚ)) * (X 5) + (C (1 / 18 : ℚ)) * (X 7) + (C (-1 / 18 : ℚ)) * (X 10) + (C (1 / 36 : ℚ)) * (X 11),
  (C (1 / 3 : ℚ)) * (X 1) + (C (-1 / 9 : ℚ)) * (X 3) + (C (-1 / 6 : ℚ)) * (X 5) + (C (1 / 18 : ℚ)) * (X 7) + (C (1 / 18 : ℚ)) * (X 8) + (C (1 / 54 : ℚ)) * (X 10) + (C (-1 / 54 : ℚ)) * (X 11),
  (C (1 / 6 : ℚ)) * (X 5) + (C (-1 / 18 : ℚ)) * (X 7) + (C (-1 / 18 : ℚ)) * (X 10) + (C (1 / 36 : ℚ)) * (X 11),
  (C (1 / 6 : ℚ)) * (X 5) + (C (-1 / 18 : ℚ)) * (X 7) + (C (-1 / 18 : ℚ)) * (X 10) + (C (1 / 36 : ℚ)) * (X 11),
  1 + (C (-2 / 3 : ℚ)) * (X 0) + (C (-1 / 3 : ℚ)) * (X 2) + (C (1 / 6 : ℚ)) * (X 3) + (C (-1 / 6 : ℚ)) * (X 6) + (C (1 / 12 : ℚ)) * (X 7) + (C (-1 / 30 : ℚ)) * (X 9) + (C (1 / 12 : ℚ)) * (X 10) + (C (-1 / 30 : ℚ)) * (X 11),
  (C (1 / 12 : ℚ)) * (X 6) + (C (1 / 36 : ℚ)) * (X 7) + (C (1 / 60 : ℚ)) * (X 9) + (C (1 / 36 : ℚ)) * (X 10) + (C (1 / 90 : ℚ)) * (X 11),
  (C (1 / 12 : ℚ)) * (X 6) + (C (1 / 36 : ℚ)) * (X 7) + (C (1 / 60 : ℚ)) * (X 9) + (C (1 / 36 : ℚ)) * (X 10) + (C (1 / 90 : ℚ)) * (X 11),
  (C (1 / 6 : ℚ)) * (X 2) + (C (1 / 18 : ℚ)) * (X 3) + (C (-1 / 12 : ℚ)) * (X 6) + (C (-1 / 36 : ℚ)) * (X 7) + (C (-1 / 60 : ℚ)) * (X 9) + (C (-1 / 108 : ℚ)) * (X 10) + (C (-1 / 540 : ℚ)) * (X 11),
  (C (1 / 6 : ℚ)) * (X 2) + (C (1 / 18 : ℚ)) * (X 3) + (C (-1 / 12 : ℚ)) * (X 6) + (C (-1 / 36 : ℚ)) * (X 7) + (C (1 / 60 : ℚ)) * (X 9) + (C (1 / 36 : ℚ)) * (X 10) + (C (1 / 90 : ℚ)) * (X 11),
  (C (1 / 12 : ℚ)) * (X 6) + (C (1 / 36 : ℚ)) * (X 7) + (C (-1 / 60 : ℚ)) * (X 9) + (C (-1 / 108 : ℚ)) * (X 10) + (C (-1 / 540 : ℚ)) * (X 11),
  (C (1 / 12 : ℚ)) * (X 6) + (C (1 / 36 : ℚ)) * (X 7) + (C (-1 / 60 : ℚ)) * (X 9) + (C (-1 / 108 : ℚ)) * (X 10) + (C (-1 / 540 : ℚ)) * (X 11),
  (C (1 / 3 : ℚ)) * (X 0) + (C (-1 / 6 : ℚ)) * (X 2) + (C (-1 / 12 : ℚ)) * (X 6) + (C (1 / 60 : ℚ)) * (X 9),
  (C (1 / 3 : ℚ)) * (X 0) + (C (-1 / 6 : ℚ)) * (X 2) + (C (1 / 18 : ℚ)) * (X 3) + (C (-1 / 12 : ℚ)) * (X 6) + (C (1 / 36 : ℚ)) * (X 7) + (C (1 / 60 : ℚ)) * (X 9) + (C (-1 / 36 : ℚ)) * (X 10) + (C (1 / 90 : ℚ)) * (X 11),
  (C (1 / 12 : ℚ)) * (X 6) + (C (-1 / 60 : ℚ)) * (X 9) + (C (1 / 54 : ℚ)) * (X 10) + (C (-1 / 540 : ℚ)) * (X 11),
  (C (1 / 12 : ℚ)) * (X 6) + (C (-1 / 60 : ℚ)) * (X 9) + (C (1 / 54 : ℚ)) * (X 10) + (C (-1 / 540 : ℚ)) * (X 11),
  (C (1 / 6 : ℚ)) * (X 2) + (C (-1 / 12 : ℚ)) * (X 6) + (C (1 / 60 : ℚ)) * (X 9),
  (C (1 / 6 : ℚ)) * (X 2) + (C (-1 / 12 : ℚ)) * (X 6) + (C (-1 / 60 : ℚ)) * (X 9) + (C (1 / 54 : ℚ)) * (X 10) + (C (-1 / 540 : ℚ)) * (X 11),
  (C (1 / 12 : ℚ)) * (X 6) + (C (1 / 60 : ℚ)) * (X 9),
  (C (1 / 12 : ℚ)) * (X 6) + (C (1 / 60 : ℚ)) * (X 9)]

def affineCoordinates : Fin 12 → P25 := ![
  (C (-37 / 6 : ℚ)) * 1 + (C (29 / 12 : ℚ)) * (X 0) + (C (29 / 6 : ℚ)) * (X 1) + (C (9 / 4 : ℚ)) * (X 3) + (C (9 : ℚ)) * (X 4) + (C (23 / 4 : ℚ)) * (X 6) + (C (-5 / 4 : ℚ)) * (X 7) + (C (3 / 2 : ℚ)) * (X 10) + (C (18 : ℚ)) * (X 11) + (C (15 : ℚ)) * (X 13) + (C (-6 : ℚ)) * (X 14) + (C (6 : ℚ)) * (X 17),
  (C (27 : ℚ)) * 1 + (C (-39 / 4 : ℚ)) * (X 0) + (C (-39 / 2 : ℚ)) * (X 1) + (C (-39 / 4 : ℚ)) * (X 3) + (C (-36 : ℚ)) * (X 4) + (C (-93 / 4 : ℚ)) * (X 6) + (C (27 / 4 : ℚ)) * (X 7) + (C (-15 / 2 : ℚ)) * (X 10) + (C (-66 : ℚ)) * (X 11) + (C (-51 : ℚ)) * (X 13) + (C (21 : ℚ)) * (X 14) + (C (-15 : ℚ)) * (X 17) + (C (6 : ℚ)) * (X 19),
  (C (-83 / 3 : ℚ)) * 1 + (C (125 / 12 : ℚ)) * (X 0) + (C (125 / 6 : ℚ)) * (X 1) + (C (39 / 4 : ℚ)) * (X 3) + (C (39 : ℚ)) * (X 4) + (C (101 / 4 : ℚ)) * (X 6) + (C (-23 / 4 : ℚ)) * (X 7) + (C (15 / 2 : ℚ)) * (X 10) + (C (72 : ℚ)) * (X 11) + (C (57 : ℚ)) * (X 13) + (C (-21 : ℚ)) * (X 14) + (C (15 : ℚ)) * (X 17) + (C (-6 : ℚ)) * (X 19),
  (C (159 : ℚ)) * 1 + (C (-117 / 2 : ℚ)) * (X 0) + (C (-117 : ℚ)) * (X 1) + (C (-111 / 2 : ℚ)) * (X 3) + (C (-222 : ℚ)) * (X 4) + (C (-297 / 2 : ℚ)) * (X 6) + (C (75 / 2 : ℚ)) * (X 7) + (C (-45 : ℚ)) * (X 10) + (C (-378 : ℚ)) * (X 11) + (C (-288 : ℚ)) * (X 13) + (C (108 : ℚ)) * (X 14) + (C (-90 : ℚ)) * (X 17) + (C (18 : ℚ)) * (X 19),
  1 + (-(X 0)) + (X 1),
  (C (-77 : ℚ)) * 1 + (C (113 / 4 : ℚ)) * (X 0) + (C (113 / 2 : ℚ)) * (X 1) + (C (105 / 4 : ℚ)) * (X 3) + (C (111 : ℚ)) * (X 4) + (C (291 / 4 : ℚ)) * (X 6) + (C (-81 / 4 : ℚ)) * (X 7) + (C (45 / 2 : ℚ)) * (X 10) + (C (192 : ℚ)) * (X 11) + (C (147 : ℚ)) * (X 13) + (C (-57 : ℚ)) * (X 14) + (C (45 : ℚ)) * (X 17) + (C (-12 : ℚ)) * (X 19),
  (C (229 / 3 : ℚ)) * 1 + (C (-331 / 12 : ℚ)) * (X 0) + (C (-331 / 6 : ℚ)) * (X 1) + (C (-105 / 4 : ℚ)) * (X 3) + (C (-105 : ℚ)) * (X 4) + (C (-283 / 4 : ℚ)) * (X 6) + (C (73 / 4 : ℚ)) * (X 7) + (C (-45 / 2 : ℚ)) * (X 10) + (C (-180 : ℚ)) * (X 11) + (C (-141 : ℚ)) * (X 13) + (C (51 : ℚ)) * (X 14) + (C (-45 : ℚ)) * (X 17) + (C (12 : ℚ)) * (X 19),
  (C (-153 : ℚ)) * 1 + (C (111 / 2 : ℚ)) * (X 0) + (C (111 : ℚ)) * (X 1) + (C (105 / 2 : ℚ)) * (X 3) + (C (210 : ℚ)) * (X 4) + (C (279 / 2 : ℚ)) * (X 6) + (C (-69 / 2 : ℚ)) * (X 7) + (C (45 : ℚ)) * (X 10) + (C (396 : ℚ)) * (X 11) + (C (306 : ℚ)) * (X 13) + (C (-126 : ℚ)) * (X 14) + (C (90 : ℚ)) * (X 17) + (C (-36 : ℚ)) * (X 19),
  (C (79 : ℚ)) * 1 + (C (-121 / 4 : ℚ)) * (X 0) + (C (-121 / 2 : ℚ)) * (X 1) + (C (-105 / 4 : ℚ)) * (X 3) + (C (-105 : ℚ)) * (X 4) + (C (-291 / 4 : ℚ)) * (X 6) + (C (81 / 4 : ℚ)) * (X 7) + (C (-45 / 2 : ℚ)) * (X 10) + (C (-180 : ℚ)) * (X 11) + (C (-135 : ℚ)) * (X 13) + (C (45 : ℚ)) * (X 14) + (C (-45 : ℚ)) * (X 17),
  (C (685 / 3 : ℚ)) * 1 + (C (-985 / 12 : ℚ)) * (X 0) + (C (-985 / 6 : ℚ)) * (X 1) + (C (-315 / 4 : ℚ)) * (X 3) + (C (-315 : ℚ)) * (X 4) + (C (-865 / 4 : ℚ)) * (X 6) + (C (235 / 4 : ℚ)) * (X 7) + (C (-135 / 2 : ℚ)) * (X 10) + (C (-540 : ℚ)) * (X 11) + (C (-435 : ℚ)) * (X 13) + (C (165 : ℚ)) * (X 14) + (C (-135 : ℚ)) * (X 17),
  (C (-153 : ℚ)) * 1 + (C (111 / 2 : ℚ)) * (X 0) + (C (111 : ℚ)) * (X 1) + (C (105 / 2 : ℚ)) * (X 3) + (C (210 : ℚ)) * (X 4) + (C (279 / 2 : ℚ)) * (X 6) + (C (-69 / 2 : ℚ)) * (X 7) + (C (45 : ℚ)) * (X 10) + (C (360 : ℚ)) * (X 11) + (C (270 : ℚ)) * (X 13) + (C (-90 : ℚ)) * (X 14) + (C (90 : ℚ)) * (X 17),
  (C (-150 : ℚ)) * 1 + (C (105 / 2 : ℚ)) * (X 0) + (C (105 : ℚ)) * (X 1) + (C (105 / 2 : ℚ)) * (X 3) + (C (210 : ℚ)) * (X 4) + (C (315 / 2 : ℚ)) * (X 6) + (C (-105 / 2 : ℚ)) * (X 7) + (C (45 : ℚ)) * (X 10) + (C (360 : ℚ)) * (X 11) + (C (270 : ℚ)) * (X 13) + (C (-90 : ℚ)) * (X 14) + (C (90 : ℚ)) * (X 17)]

def cladeParam : P25 →ₐ[ℚ] P3 := aeval probabilities
def normalParam : P12 →ₐ[ℚ] P3 := aeval monomials
def linearMap : P25 →ₐ[ℚ] P12 := aeval linearClades
def coordinateMap : P12 →ₐ[ℚ] P25 := aeval affineCoordinates

/-- Five quadratics and four cubics, in triangular order. Coordinate order:
 z,y,yz,yz³,x,xy,xyz,xyz³,xy³,xy³z,xy³z³,xy³z⁶. -/
def graphGenerators : Fin 9 → P12 := ![
  X 5 - X 4 * X 1,
  X 2 - X 1 * X 0,
  X 6 - X 5 * X 0,
  X 3 - X 2 * X 0 ^ 2,
  X 7 - X 4 * X 3,
  X 8 - X 5 * X 1 ^ 2,
  X 9 - X 8 * X 0,
  X 10 - X 7 * X 1 ^ 2,
  X 11 - X 7 * X 3 * X 1]

def graphIdeal : Ideal P12 := Ideal.span (Set.range graphGenerators)
def baseSection : P3 →ₐ[ℚ] P12 := aeval ![X 4, X 1, X 0]

/-- The affine equations cutting out the clade-coordinate subspace. -/
def linearResiduals (i : Fin 25) : P25 :=
  X i - coordinateMap (linearMap (X i))

/-- Complete generators in the original 25 clade coordinates. -/
def cladeIdeal : Ideal P25 := Ideal.span
  (Set.range linearResiduals ∪ Set.range (fun i => coordinateMap (graphGenerators i)))

/-- Polynomial invariants can equivalently be tested on all strictly positive,
finite transformed edge lengths. Rational points already determine the ideal. -/
def AdmissibleInvariant (f : P25) : Prop :=
  ∀ t : Fin 3 → ℚ, (∀ i, 0 < t i ∧ t i < 1) → eval t (cladeParam f) = 0

def badPoint : Fin 12 → ℚ := ![0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]
def badEval : P12 →ₐ[ℚ] ℚ := aeval badPoint

/-- The span of constant, linear and quadratic monomials. -/
def quadraticSpace (n : ℕ) : Submodule ℚ (MvPolynomial (Fin n) ℚ) :=
  Submodule.span ℚ ({1} ∪ Set.range X ∪
    Set.range (fun ij : Fin n × Fin n => X ij.1 * X ij.2))

/-- Sum the coefficients in the 3 by 3 rectangle with z-exponent zero. -/
def rectangle : P3 →ₗ[ℚ] ℚ :=
  ∑ a : Fin 3, ∑ b : Fin 3,
    lcoeff ℚ (Finsupp.single 0 a.val + Finsupp.single 1 b.val)

def quadraticInvariants : Set P12 :=
  {p | p ∈ quadraticSpace 12 ∧ normalParam p = 0}

def cladeQuadraticInvariants : Set P25 :=
  {p | p ∈ quadraticSpace 25 ∧ cladeParam p = 0}

-- END EXACT DEFINITIONS
end
end CladeIdeal

namespace CladeIdealChallenge
open CladeIdeal

theorem normal_kernel : RingHom.ker normalParam.toRingHom = graphIdeal := by
  sorry

theorem full_clade_ideal : RingHom.ker cladeParam.toRingHom = cladeIdeal := by
  sorry

theorem admissible_invariant_iff (f : P25) :
    AdmissibleInvariant f ↔ f ∈ cladeIdeal := by
  sorry

theorem normal_kernel_not_generated_by_quadratics :
    RingHom.ker normalParam.toRingHom ≠ Ideal.span quadraticInvariants := by
  sorry

theorem clade_kernel_not_generated_by_quadratics :
    RingHom.ker cladeParam.toRingHom ≠ Ideal.span cladeQuadraticInvariants := by
  sorry

end CladeIdealChallenge
