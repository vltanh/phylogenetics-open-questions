import Mathlib

noncomputable section
open scoped BigOperators

/-!
The concrete factorial-moment map of the no-immortal-link indel process.
`M` is ancestral length, `a` the ancestral count of one distinguished symbol,
`p` its reset probability, `β` the mean descendant length per ancestor,
`c` the birth-geometric parameter, and `d = exp (-(μ + ν)t)`.

The probability model's PGF is the cited background input.  These definitions
are exactly its first and second logarithmic derivatives at (1,1), written
using its two linear numerator factors.  No inverse or injectivity property
is assumed.  The real-valued extension includes all integer count models.
-/

namespace TkfComposition

def h (β c : ℝ) : ℝ := β - c

def slopeOne (β c p d : ℝ) : ℝ := h β c * p + d * (1 - p)

def slopeZero (β c p d : ℝ) : ℝ := h β c * p - d * p

def numeratorMean (M a β c p d : ℝ) : ℝ :=
  a * slopeOne β c p d + (M - a) * slopeZero β c p d

def meanCount (M a β c p d : ℝ) : ℝ :=
  numeratorMean M a β c p d + M * c * p

def crossLength (M a β c p d : ℝ) : ℝ :=
  M * c ^ 2 * p - h β c * numeratorMean M a β c p d

def secondCount (M a β c p d : ℝ) : ℝ :=
  M * c ^ 2 * p ^ 2 - a * slopeOne β c p d ^ 2 -
    (M - a) * slopeZero β c p d ^ 2

def meanLength (M β : ℝ) : ℝ := M * β

def secondLength (M β c : ℝ) : ℝ := M * (c ^ 2 - h β c ^ 2)

def contrastMean (M a β c p d : ℝ) : ℝ :=
  meanCount M a β c p d - p * meanLength M β

def contrastSquare (M a β c p d : ℝ) : ℝ :=
  -secondCount M a β c p d + 2 * p * crossLength M a β c p d -
    p ^ 2 * secondLength M β c

def observable (M a β c p d : ℝ) : ℝ × ℝ × ℝ :=
  (meanCount M a β c p d, crossLength M a β c p d,
    secondCount M a β c p d)

def admissible (M a p d : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ M ∧ 0 ≤ p ∧ p ≤ 1 ∧ 0 < d

def silent (M a p : ℝ) : Prop :=
  (p = 0 ∧ a = 0) ∨ (p = 1 ∧ a = M)

def recoverComposition (M β c mean cross : ℝ) : ℝ :=
  (cross + h β c * mean) / (M * β * c)

def positiveRoot (A B S : ℝ) : ℝ :=
  (Real.sqrt (B ^ 2 + 4 * A * S) - B) / (2 * A)

def recoverCount (M p delta d : ℝ) : ℝ := M * p + delta / d

/-- A normalized linear numerator factor for a projected alphabet. -/
def linearFactor (β c u s w : ℝ) : ℝ := 1 + h β c * s + u * w

/-- The common normalized linear denominator of the PGF. -/
def denominator (c p s w : ℝ) : ℝ := 1 - c * s - c * p * w

/-- The actual rational PGF in total-length/count coordinates; powers are
natural ancestral counts.  The change of variables is z_one=1+s+w,
z_other=1+s. -/
def projectedPgf (a b : ℕ) (β c p d s w : ℝ) : ℝ :=
  linearFactor β c (slopeOne β c p d) s w ^ a *
  linearFactor β c (slopeZero β c p d) s w ^ b /
  denominator c p s w ^ (a + b)

/-- Value-one bivariate second jets, with actual derivatives (no factorial
normalization).  Variables are total-length direction and one count. -/
@[ext] structure Jet where
  n : ℝ
  x : ℝ
  nn : ℝ
  nx : ℝ
  xx : ℝ

namespace Jet

def unit : Jet := ⟨0, 0, 0, 0, 0⟩

def mul (u v : Jet) : Jet :=
  ⟨u.n + v.n, u.x + v.x,
   u.nn + v.nn + 2 * u.n * v.n,
   u.nx + v.nx + u.n * v.x + u.x * v.n,
   u.xx + v.xx + 2 * u.x * v.x⟩

def knn (u : Jet) : ℝ := u.nn - u.n ^ 2
def knx (u : Jet) : ℝ := u.nx - u.n * u.x
def kxx (u : Jet) : ℝ := u.xx - u.x ^ 2

def affine (n x : ℝ) : Jet := ⟨n, x, 0, 0, 0⟩

def geometric (c p : ℝ) : Jet :=
  ⟨c, c * p, 2 * c ^ 2, 2 * c ^ 2 * p, 2 * c ^ 2 * p ^ 2⟩

def family (β c p u : ℝ) : Jet := mul (affine (h β c) u) (geometric c p)

end Jet

def countSymbol {α : Type*} [DecidableEq α] (i : α) : List α → ℕ
  | [] => 0
  | s :: ss => (if s = i then 1 else 0) + countSymbol i ss

/-- The jet of the product of one actual PGF factor per ancestral symbol. -/
def rootJet {α : Type*} [DecidableEq α] (i : α) (β c p d : ℝ) : List α → Jet
  | [] => Jet.unit
  | s :: ss => Jet.mul
      (Jet.family β c p (if s = i then slopeOne β c p d else slopeZero β c p d))
      (rootJet i β c p d ss)

def rootObservable {α : Type*} [DecidableEq α] (i : α) (β c p d : ℝ)
    (root : List α) : ℝ × ℝ × ℝ :=
  ((rootJet i β c p d root).x, (rootJet i β c p d root).knx,
    (rootJet i β c p d root).kxx)

/-- A general-alphabet single-ancestor PGF, where r is the reset-weighted
mean of the test variables and z is the ancestor's test variable. -/
def familyPgf (β c d r z : ℝ) : ℝ :=
  (1 + h β c * (r - 1) + d * (z - r)) / (1 - c * (r - 1))

/-- The weighted mean of single-ancestor PGFs when the reset weights sum to one. -/
def meanFamilyPgf (β c r : ℝ) : ℝ :=
  (1 + h β c * (r - 1)) / (1 - c * (r - 1))

/-- The quotient-rule derivative after β'=(birth-μ)β, c'=birthβ,
and d'=-(μ+ν)d. -/
def familyDerivative (birth μ ν β c d r z : ℝ) : ℝ :=
  ((-μ * β * (r - 1) - (μ + ν) * d * (z - r)) * (1 - c * (r - 1)) +
    (1 + h β c * (r - 1) + d * (z - r)) * birth * β * (r - 1)) /
    (1 - c * (r - 1)) ^ 2

def pointMass {α : Type*} [DecidableEq α] (M : ℝ) (p a : α → ℝ) : Prop :=
  ∃ j : α, (∀ i, p i = if i = j then 1 else 0) ∧
    (∀ i, a i = if i = j then M else 0)

/-- Value-one univariate third jet, with actual derivatives. -/
@[ext] structure LengthJet where
  n : ℝ
  nn : ℝ
  nnn : ℝ

namespace LengthJet

def unit : LengthJet := ⟨0, 0, 0⟩

def mul (u v : LengthJet) : LengthJet :=
  ⟨u.n + v.n, u.nn + 2 * u.n * v.n + v.nn,
    u.nnn + 3 * u.nn * v.n + 3 * u.n * v.nn + v.nnn⟩

def second (u : LengthJet) : ℝ := u.nn - u.n ^ 2
def third (u : LengthJet) : ℝ := u.nnn - 3 * u.nn * u.n + 2 * u.n ^ 3
def affine (a : ℝ) : LengthJet := ⟨a, 0, 0⟩
def geometric (c : ℝ) : LengthJet := ⟨c, 2 * c ^ 2, 6 * c ^ 3⟩
def family (β c : ℝ) : LengthJet := mul (affine (h β c)) (geometric c)

end LengthJet

/-- Third jet of the actual product of M length-family PGFs. -/
def rootLengthJet (β c : ℝ) : ℕ → LengthJet
  | 0 => LengthJet.unit
  | M + 1 => LengthJet.mul (LengthJet.family β c) (rootLengthJet β c M)

def thirdLength (M β c : ℝ) : ℝ := 2 * M * (c ^ 3 + h β c ^ 3)
def lengthObservable (M β c : ℝ) : ℝ × ℝ × ℝ :=
  (meanLength M β, secondLength M β c, thirdLength M β c)
def lengthJetObservable (M : ℕ) (β c : ℝ) : ℝ × ℝ × ℝ :=
  ((rootLengthJet β c M).n, (rootLengthJet β c M).second,
    (rootLengthJet β c M).third)

def recoverLengthBeta (mean second third : ℝ) : ℝ :=
  Real.sqrt (2 * third / mean - 3 * (second / mean) ^ 2)
def recoverLengthC (mean second third : ℝ) : ℝ :=
  (recoverLengthBeta mean second third + second / mean) / 2
def recoverAncestorLength (mean second third : ℝ) : ℝ :=
  mean / recoverLengthBeta mean second third

/-- Scaled insertion/deletion parameterization, including the critical case. -/
def indelBeta (birth death : ℝ) : ℝ := Real.exp (birth - death)
def indelC (birth death : ℝ) : ℝ :=
  if birth = death then birth
  else birth * (Real.exp (birth - death) - 1) / (birth - death)
def recoverBirth (β c : ℝ) : ℝ :=
  if β = 1 then c else c * Real.log β / (β - 1)
def recoverDeath (β c : ℝ) : ℝ := recoverBirth β c - Real.log β

/-- Joint observables are actual products of family jets of an arbitrary root.
The first component contains the first three length factorial cumulants. -/
def jointRootObservable {α : Type*} [DecidableEq α]
    (root : List α) (β c : ℝ) (p : α → ℝ) (d : ℝ) :
    (ℝ × ℝ × ℝ) × (α → ℝ × ℝ × ℝ) :=
  (lengthJetObservable root.length β c, fun i => rootObservable i β c (p i) d root)

end TkfComposition

namespace TkfComposition

/-- Third count factorial cumulant of the same rational family product. -/
def thirdCount (M a β c p d : ℝ) : ℝ :=
  2 * (a * slopeOne β c p d ^ 3 + (M - a) * slopeZero β c p d ^ 3 +
    M * (c * p) ^ 3)

/-- The actual third jet of one projected count-family PGF. -/
def countFamilyJet (c p u : ℝ) : LengthJet :=
  LengthJet.mul (LengthJet.affine u) (LengthJet.geometric (c * p))

def rootCountJet {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) : List α → LengthJet
  | [] => LengthJet.unit
  | s :: ss => LengthJet.mul
      (countFamilyJet c p (if s = i then slopeOne β c p d else slopeZero β c p d))
      (rootCountJet i β c p d ss)

def noBirthObservable (M a β p d : ℝ) : ℝ × ℝ × ℝ :=
  (meanCount M a β 0 p d, secondCount M a β 0 p d, thirdCount M a β 0 p d)

def noBirthRootObservable {α : Type*} [DecidableEq α]
    (i : α) (β p d : ℝ) (root : List α) : ℝ × ℝ × ℝ :=
  ((rootCountJet i β 0 p d root).n, (rootCountJet i β 0 p d root).second,
    (rootCountJet i β 0 p d root).third)

/-- Unnormalized variance and third central moment of the ancestor slopes. -/
def noBirthSpread (M : ℝ) (o : ℝ × ℝ × ℝ) : ℝ := -M * o.2.1 - o.1 ^ 2
def noBirthSkew (M : ℝ) (o : ℝ × ℝ × ℝ) : ℝ :=
  M ^ 2 * o.2.2 / 2 + 3 * M * o.1 * o.2.1 + 2 * o.1 ^ 3

def recoverNoBirthDecay (M : ℝ) (o : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (noBirthSkew M o ^ 2 + 4 * noBirthSpread M o ^ 3) /
    (M * noBirthSpread M o)

def recoverNoBirthCount (M : ℝ) (o : ℝ × ℝ × ℝ) : ℝ :=
  (M - noBirthSkew M o / (noBirthSpread M o * recoverNoBirthDecay M o)) / 2

def recoverNoBirthComposition (M β : ℝ) (o : ℝ × ℝ × ℝ) : ℝ :=
  (o.1 - recoverNoBirthCount M o * recoverNoBirthDecay M o) /
    (M * (β - recoverNoBirthDecay M o))

end TkfComposition
