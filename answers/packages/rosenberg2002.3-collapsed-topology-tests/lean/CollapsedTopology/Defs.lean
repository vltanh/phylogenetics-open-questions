import Mathlib

/-!
Theorem-free definitions shared with the independent Palomar challenge.
`x = exp (-T3)` and `y = exp (-T2)`.  The three coordinates record
the first interspecific coalescence, not a random one-copy restriction.
-/

noncomputable section

namespace CollapsedTopology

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

-- New definitions for question rosenberg2002.3.  The preceding finite law and
-- inverse definitions are reproduced, with attribution, from PR #305.
def PositiveLaw (p : Law) : Prop :=
  0 < p.ab ∧ 0 < p.ac ∧ 0 < p.bc ∧ p.ab + p.ac + p.bc = 1

def exchangeBC (p : Law) : Law := ⟨p.ac, p.ab, p.bc⟩
def outgroupA (x y : ℝ) : Law :=
  ⟨outgroupCoord x y / 18, outgroupCoord x y / 18, 1 - outgroupCoord x y / 9⟩
def contrast (p : Law) : ℝ := p.ab - p.ac
def pooled (p : Law) : Law := ⟨(p.ab + p.ac) / 2, (p.ab + p.ac) / 2, p.bc⟩
def score (q p : Law) : ℝ := q.ab * Real.log p.ab +
  q.ac * Real.log p.ac + q.bc * Real.log p.bc

def NearStar (p : Law) : Prop :=
  PositiveLaw p ∧ 0 < uCoord p ∧ 0 < vCoord p ∧ vCoord p < uCoord p ^ 3 ∧
  0 < uCoord (exchangeBC p) ∧ 0 < vCoord (exchangeBC p) ∧
    vCoord (exchangeBC p) < uCoord (exchangeBC p) ^ 3

inductive Topology where
  | ab | ac | bc
  deriving DecidableEq

noncomputable def thresholdChoice (tau d : ℝ) : Topology :=
  if tau < d then .ab else if d < -tau then .ac else .bc

def likelihood (i j k : ℕ) (p : Law) : ℝ := p.ab ^ i * p.ac ^ j * p.bc ^ k
def conditionalParameter (p : Law) : ℝ := p.ab / (p.ab + p.ac)
def coinLikelihood (i j : ℕ) (theta : ℝ) : ℝ := theta ^ i * (1 - theta) ^ j

def categoryWeight (p : Law) (i : Fin 3) : ℝ :=
  if i = 0 then p.ab else if i = 1 then p.ac else p.bc

-- A fully explicit finite experiment.  A randomized test assigns a rejection
-- probability to every ordered L-locus sample.  The impossibility theorem is
-- valid for every real-valued function, hence in particular for tests in [0,1].
def rejectionProbability (L : ℕ) (phi : (Fin L → Fin 3) → ℝ) (p : Law) : ℝ :=
  ∑ sample : Fin L → Fin 3, phi sample * ∏ i : Fin L, categoryWeight p (sample i)

end CollapsedTopology
