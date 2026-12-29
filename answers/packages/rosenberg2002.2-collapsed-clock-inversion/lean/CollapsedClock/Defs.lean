import Mathlib

/-!
Theorem-free definitions shared with the independent Palomar challenge.
`x = exp (-T3)` and `y = exp (-T2)`.  The three coordinates record
the first interspecific coalescence, not a random one-copy restriction.
-/

noncomputable section

namespace CollapsedClock

@[ext] structure Law where
  ab : ℝ
  ac : ℝ
  bc : ℝ

def IsLaw (p : Law) : Prop :=
  0 ≤ p.ab ∧ 0 ≤ p.ac ∧ 0 ≤ p.bc ∧ p.ab + p.ac + p.bc = 1

def FiniteDomain (x y : ℝ) : Prop := 0 < x ∧ x ≤ 1 ∧ 0 < y ∧ y ≤ 1
def Interior (x y : ℝ) : Prop := 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1

-- Starting from two A lineages and one B lineage, the internal branch
-- has an unabsorbed two-A state, an unabsorbed one-A state, and AB absorption.
def stayTwo (y : ℝ) : ℝ := y ^ 3
def reachOne (y : ℝ) : ℝ := (y - y ^ 3) / 2
def hitAB (y : ℝ) : ℝ := 1 - stayTwo y - reachOne y

def rootThree : Law := ⟨1 / 3, 1 / 3, 1 / 3⟩

-- Of the six pairs at the root, two are AB, two AC, one BC, and one AA.
-- An AA event leaves three lineages with three equally likely pairs.
def rootFourA : Law :=
  ⟨2 / 6 + (1 / 6) * rootThree.ab,
   2 / 6 + (1 / 6) * rootThree.ac,
   1 / 6 + (1 / 6) * rootThree.bc⟩

def rootFourC : Law :=
  ⟨1 / 6 + (1 / 6) * rootThree.ab,
   2 / 6 + (1 / 6) * rootThree.ac,
   2 / 6 + (1 / 6) * rootThree.bc⟩

def oneRootWeight (x y : ℝ) : ℝ := (1 - x) * y + x * reachOne y
def twoRootWeight (x y : ℝ) : ℝ := x * stayTwo y
def earlyWeight (x y : ℝ) : ℝ := (1 - x) * (1 - y) + x * hitAB y

-- Complete finite first-event law for the (2,1,1) design.
def rawSister (x y : ℝ) : Law :=
  ⟨earlyWeight x y + oneRootWeight x y * rootThree.ab +
      twoRootWeight x y * rootFourA.ab,
   oneRootWeight x y * rootThree.ac + twoRootWeight x y * rootFourA.ac,
   oneRootWeight x y * rootThree.bc + twoRootWeight x y * rootFourA.bc⟩

def sister (x y : ℝ) : Law :=
  ⟨1 - y * (2 - x) / 3 - 5 * x * y ^ 3 / 18,
   y * (2 - x) / 6 + 2 * x * y ^ 3 / 9,
   y * (2 - x) / 6 + x * y ^ 3 / 18⟩

-- For (1,1,2), the C pair survives its whole pendant branch with probability xy.
def rawOutgroup (x y : ℝ) : Law :=
  ⟨1 - y + y * ((1 - x * y) * rootThree.ab + x * y * rootFourC.ab),
   y * ((1 - x * y) * rootThree.ac + x * y * rootFourC.ac),
   y * ((1 - x * y) * rootThree.bc + x * y * rootFourC.bc)⟩

def outgroup (x y : ℝ) : Law :=
  ⟨1 - 2 * y / 3 - x * y ^ 2 / 9,
   y / 3 + x * y ^ 2 / 18,
   y / 3 + x * y ^ 2 / 18⟩

def single (y : ℝ) : Law := ⟨1 - 2 * y / 3, y / 3, y / 3⟩
def swapSisters (p : Law) : Law := ⟨p.ab, p.bc, p.ac⟩

def uCoord (p : Law) : ℝ := 8 * p.bc - 2 * p.ac
def vCoord (p : Law) : ℝ := 6 * (p.ac - p.bc)
def uParam (x y : ℝ) : ℝ := y * (2 - x)
def vParam (x y : ℝ) : ℝ := x * y ^ 3

def uvLaw (u v : ℝ) : Law :=
  ⟨1 - u / 3 - 5 * v / 18, u / 6 + 2 * v / 9, u / 6 + v / 18⟩

def Feasible (u v : ℝ) : Prop :=
  0 < u ∧ 0 < v ∧ v ≤ u ^ 3 ∧ u + v ≤ 2
def StrictFeasible (u v : ℝ) : Prop :=
  0 < u ∧ 0 < v ∧ v < u ^ 3 ∧ u + v < 2

def cubic (u v z : ℝ) : ℝ := 2 * z ^ 3 - u * z ^ 2 - v
def secantFactor (u y z : ℝ) : ℝ :=
  2 * (z ^ 2 + z * y + y ^ 2) - u * (z + y)
def inverseX (u y : ℝ) : ℝ := 2 - u / y

def lowerEndpoint (u : ℝ) : ℝ := u / 2
def upperEndpoint (u : ℝ) : ℝ := min u 1
def midpoint (l r : ℝ) : ℝ := (l + r) / 2

def bracketStep (u v : ℝ) (b : ℝ × ℝ) : ℝ × ℝ :=
  let m := midpoint b.1 b.2
  if cubic u v m ≤ 0 then (m, b.2) else (b.1, m)

def brackets (u v : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lowerEndpoint u, upperEndpoint u)
  | k + 1 => bracketStep u v (brackets u v k)

def outgroupCoord (x y : ℝ) : ℝ := 6 * y + x * y ^ 2
def outgroupFibre (w y : ℝ) : Prop :=
  0 < y ∧ y < 1 ∧ 6 * y < w ∧ w < 6 * y + y ^ 2
def outgroupX (w y : ℝ) : ℝ := (w - 6 * y) / y ^ 2

def IdentifiesTwo (f : ℝ → ℝ → Law) : Prop :=
  ∀ ⦃x y x' y' : ℝ⦄, Interior x y → Interior x' y' →
    f x y = f x' y' → x = x' ∧ y = y'

-- This function is used only with positive allocations totalling at most four.
def allocationLaw (r s q : ℕ) (x y : ℝ) : Law :=
  if r = 2 then sister x y else if s = 2 then swapSisters (sister x y)
  else if q = 2 then outgroup x y else single y

def probabilityJacobian (x y : ℝ) : ℝ :=
  (-y / 6 + 2 * y ^ 3 / 9) * ((2 - x) / 6 + x * y ^ 2 / 6) -
  ((2 - x) / 6 + 2 * x * y ^ 2 / 3) * (-y / 6 + y ^ 3 / 18)

def timeJacobian (x y : ℝ) : ℝ := x * y * probabilityJacobian x y

-- Arbitrarily many copies of C with two copies of A and one of B.
def pairRate (k : ℝ) : ℝ := k * (k - 1) / 2
def modeOne (k : ℝ) : ℝ := (k - 1) / (k + 1)
def modeThree (k : ℝ) : ℝ := (k - 1) * (k - 2) / ((k + 1) * (k + 2))

def rootOneMany (k : ℝ) : Law :=
  ⟨2 / (3 * (k + 1)), (3 * k + 1) / (6 * (k + 1)),
    (3 * k + 1) / (6 * (k + 1))⟩

def rootTwoMany (k : ℝ) : Law :=
  ⟨(12 * k + 23) / (15 * (k + 1) * (k + 2)),
    (10 * k ^ 2 + 21 * k + 4) / (15 * (k + 1) * (k + 2)),
    (5 * k ^ 2 + 12 * k + 3) / (15 * (k + 1) * (k + 2))⟩

def modeMean (c0 c1 c3 k z : ℝ) : ℝ :=
  c0 + c1 * modeOne k * z + c3 * modeThree k * z ^ 3

def manyF (a z : ℝ) : ℝ := 1 / 3 + a * z / 6
def manyH (a b z : ℝ) : ℝ := 1 / 6 + 3 * a * z / 20 + b * z ^ 3 / 60
def manyG (a b z : ℝ) : ℝ := 1 / 18 + a * z / 30 - b * z ^ 3 / 180

def manyMeanAC (a b z : ℝ) : ℝ := 7 / 18 + 4 * a * z / 15 + b * z ^ 3 / 90
def manyMeanBC (a b z : ℝ) : ℝ := 2 / 9 + 7 * a * z / 60 - b * z ^ 3 / 180

def manyD (a b z y : ℝ) : ℝ := z * y ^ 2 * manyH a b z
def manyB (a b z y : ℝ) : ℝ := (y - z / 2) * manyF a z + z * y ^ 2 * manyG a b z

def manyLaw (a b x y : ℝ) : Law :=
  let bc := manyB a b (x * y) y
  let d := manyD a b (x * y) y
  ⟨1 - 2 * bc - d, bc + d, bc⟩

def manyRaw (a b x y : ℝ) : Law :=
  let f := manyF a (x * y)
  let ac := manyMeanAC a b (x * y)
  let bc := manyMeanBC a b (x * y)
  ⟨earlyWeight x y + oneRootWeight x y * (1 - 2 * f) +
       twoRootWeight x y * (1 - ac - bc),
    oneRootWeight x y * f + twoRootWeight x y * ac,
    oneRootWeight x y * f + twoRootWeight x y * bc⟩

def manyOutgroup (q : ℕ) (x y : ℝ) : Law := manyLaw (modeOne q) (modeThree q) x y

def manyFSecant (a b z w : ℝ) : ℝ :=
  (a ^ 2 * b * w ^ 3 * z ^ 2 + a ^ 2 * b * w ^ 2 * z ^ 3 +
   26 * a ^ 2 * w * z + 4 * a * b * w ^ 3 * z +
   4 * a * b * w ^ 2 * z ^ 2 + 4 * a * b * w * z ^ 3 +
   36 * a * w + 36 * a * z + 4 * b * w ^ 3 +
   4 * b * w ^ 2 * z + 4 * b * w * z ^ 2 + 4 * b * z ^ 3 + 40) / 2160

def manyGSecant (a b z w : ℝ) : ℝ :=
  (3 * a * b * w ^ 2 * z + 3 * a * b * w * z ^ 2 + 6 * a +
    4 * b * w ^ 2 + 4 * b * w * z + 4 * b * z ^ 2) / 2160

def manyNumerator (a b d bc z : ℝ) : ℝ :=
  manyH a b z * bc + z * manyH a b z * manyF a z / 2 - d * manyG a b z

def manyPolynomial (a b d bc z : ℝ) : ℝ :=
  z * manyNumerator a b d bc z ^ 2 - d * manyH a b z * manyF a z ^ 2

def manyInverseY (a b d bc z : ℝ) : ℝ :=
  manyNumerator a b d bc z / (manyH a b z * manyF a z)

def ManyCertificate (a b d bc z : ℝ) : Prop :=
  0 < z ∧ 0 < manyNumerator a b d bc z ∧ manyPolynomial a b d bc z = 0 ∧
  d ≤ z * manyH a b z ∧ z ^ 3 * manyH a b z ≤ d

def manyFPoly (a : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 3) + Polynomial.C (a / 6) * Polynomial.X

def manyHPoly (a b : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 6) + Polynomial.C (3 * a / 20) * Polynomial.X +
    Polynomial.C (b / 60) * Polynomial.X ^ 3

def manyGPoly (a b : ℝ) : Polynomial ℝ :=
  Polynomial.C (1 / 18) + Polynomial.C (a / 30) * Polynomial.X -
    Polynomial.C (b / 180) * Polynomial.X ^ 3

def manyInversePoly (a b d bc : ℝ) : Polynomial ℝ :=
  Polynomial.X * (manyHPoly a b * Polynomial.C bc +
    Polynomial.C (1 / 2) * Polynomial.X * manyHPoly a b * manyFPoly a -
    Polynomial.C d * manyGPoly a b) ^ 2 -
    Polynomial.C d * manyHPoly a b * manyFPoly a ^ 2

end CollapsedClock
