import Mathlib

noncomputable section
open scoped BigOperators

/- Independent specification: no proof-library imports. -/

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS

namespace TkfCompositionChallenge

open TkfComposition

theorem family_backward_identity (birth μ ν β c d r z : ℝ)
    (hden : 1 - c * (r - 1) ≠ 0) :
    familyDerivative birth μ ν β c d r z =
      μ * (1 - familyPgf β c d r z) +
      ν * (meanFamilyPgf β c r - familyPgf β c d r z) +
      birth * familyPgf β c d r z * (meanFamilyPgf β c r - 1) := by
  sorry

theorem family_initial (r z : ℝ) : familyPgf 1 0 1 r z = z := by
  sorry

theorem family_mean {α : Type*} [Fintype α] (p z : α → ℝ)
    (hp : ∑ i, p i = 1) (β c d : ℝ)
    (hden : 1 - c * ((∑ i, p i * z i) - 1) ≠ 0) :
    (∑ i, p i * familyPgf β c d (∑ j, p j * z j) (z i)) =
      meanFamilyPgf β c (∑ j, p j * z j) := by
  sorry

theorem geometric_inverse_jet (c p : ℝ) :
    Jet.mul (Jet.affine (-c) (-c * p)) (Jet.geometric c p) = Jet.unit := by
  sorry

theorem jet_cumulants_add (u v : Jet) :
    (Jet.mul u v).knn = u.knn + v.knn ∧
    (Jet.mul u v).knx = u.knx + v.knx ∧
    (Jet.mul u v).kxx = u.kxx + v.kxx := by
  sorry

theorem family_jet (β c p u : ℝ) :
    (Jet.family β c p u).n = β ∧
    (Jet.family β c p u).x = u + c * p ∧
    (Jet.family β c p u).knn = c ^ 2 - h β c ^ 2 ∧
    (Jet.family β c p u).knx = c ^ 2 * p - h β c * u ∧
    (Jet.family β c p u).kxx = c ^ 2 * p ^ 2 - u ^ 2 := by
  sorry

theorem root_jet_moments {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) (root : List α) :
    (rootJet i β c p d root).n = meanLength root.length β ∧
    (rootJet i β c p d root).x =
      meanCount root.length (countSymbol i root) β c p d ∧
    (rootJet i β c p d root).knn = secondLength root.length β c ∧
    (rootJet i β c p d root).knx =
      crossLength root.length (countSymbol i root) β c p d ∧
    (rootJet i β c p d root).kxx =
      secondCount root.length (countSymbol i root) β c p d := by
  sorry

theorem mean_formula (M a β c p d : ℝ) :
    meanCount M a β c p d = M * β * p + d * (a - M * p) := by
  sorry

theorem composition_identity (M a β c p d : ℝ) :
    crossLength M a β c p d + h β c * meanCount M a β c p d =
      M * β * c * p := by
  sorry

theorem composition_inverse {M β c : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hc : 0 < c) (a p d : ℝ) :
    recoverComposition M β c (meanCount M a β c p d)
      (crossLength M a β c p d) = p := by
  sorry

theorem contrast_mean_formula (M a β c p d : ℝ) :
    contrastMean M a β c p d = d * (a - M * p) := by
  sorry

theorem contrast_square_formula (M a β c p d : ℝ) :
    contrastSquare M a β c p d =
      d ^ 2 * (a * (1 - p) ^ 2 + (M - a) * p ^ 2) := by
  sorry

theorem contrast_quadratic (M a β c p d : ℝ) :
    M * p * (1 - p) * d ^ 2 +
      (1 - 2 * p) * contrastMean M a β c p d * d =
        contrastSquare M a β c p d := by
  sorry

theorem count_inverse {d : ℝ} (hd : 0 < d) (M a β c p : ℝ) :
    recoverCount M p (contrastMean M a β c p d) d = a := by
  sorry

theorem contrast_zero_iff {M a p d β c : ℝ}
    (hM : 0 < M) (had : admissible M a p d) :
    contrastSquare M a β c p d = 0 ↔ silent M a p := by
  sorry

theorem rate_inverse_interior {M a p d β c : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M)
    (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d) :
    positiveRoot (M * p * (1 - p))
      ((1 - 2 * p) * contrastMean M a β c p d)
      (contrastSquare M a β c p d) = d := by
  sorry

theorem rate_inverse_zero {M a d β c : ℝ} (ha : 0 < a) (hd : 0 < d) :
    contrastSquare M a β c 0 d / contrastMean M a β c 0 d = d := by
  sorry

theorem rate_inverse_one {M a d β c : ℝ} (haM : a < M) (hd : 0 < d) :
    -contrastSquare M a β c 1 d / contrastMean M a β c 1 d = d := by
  sorry

theorem scalar_fibres {M β c a b p q d e : ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hc : 0 < c)
    (ha : admissible M a p d) (hb : admissible M b q e) :
    observable M a β c p d = observable M b β c q e ↔
      p = q ∧ a = b ∧ (d = e ∨ silent M a p) := by
  sorry

theorem alphabet_point_fibres {α : Type*} [Fintype α] [DecidableEq α]
    {M β c d e : ℝ} {p q a b : α → ℝ}
    (hM : 0 < M) (hβ : 0 < β) (hc : 0 < c)
    (ha : ∀ i, admissible M (a i) (p i) d)
    (hb : ∀ i, admissible M (b i) (q i) e)
    (hsum : ∑ i, p i = 1) :
    (∀ i, observable M (a i) β c (p i) d = observable M (b i) β c (q i) e) ↔
      p = q ∧ a = b ∧ (d = e ∨ pointMass M p a) := by
  sorry

theorem root_composition_inverse {α : Type*} [DecidableEq α]
    (i : α) (root : List α) {β c : ℝ}
    (hroot : 0 < root.length) (hβ : 0 < β) (hc : 0 < c) (p d : ℝ) :
    recoverComposition root.length β c
      (rootJet i β c p d root).x (rootJet i β c p d root).knx = p := by
  sorry

theorem root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β c d e : ℝ} {p q : α → ℝ}
    (hlen : root.length = root'.length) (hroot : 0 < root.length)
    (hβ : 0 < β) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    (∀ i, rootObservable i β c (p i) d root = rootObservable i β c (q i) e root') ↔
      p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  sorry

theorem substitution_inverse (μt νt : ℝ) :
    -Real.log (Real.exp (-(μt + νt))) - μt = νt := by
  sorry

theorem silent_pgf (M : ℕ) (β c d e s w : ℝ) :
    projectedPgf 0 M β c 0 d s w = projectedPgf 0 M β c 0 e s w ∧
    projectedPgf M 0 β c 1 d s w = projectedPgf M 0 β c 1 e s w := by
  sorry

theorem silent_family_pgf (β c d e r : ℝ) :
    familyPgf β c d r r = familyPgf β c e r r := by
  sorry

theorem first_moment_collision (M β c : ℝ) :
    meanCount M 0 β c (1 / 2) (β / 4) =
      meanCount M 0 β c (3 / 7) (β / 8) := by
  sorry

theorem no_insertion_collision (M : ℕ) (β s w : ℝ) :
    projectedPgf 0 M β 0 (1 / 2) (β / 2) s w =
      projectedPgf 0 M β 0 (1 / 3) (β / 4) s w := by
  sorry

theorem empty_pgf (β c p d s w : ℝ) : projectedPgf 0 0 β c p d s w = 1 := by
  sorry

theorem composition_error_bound {M β c : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hc : 0 < c) (mean cross mean' cross' : ℝ) :
    |recoverComposition M β c mean' cross' -
      recoverComposition M β c mean cross| ≤
      (|cross' - cross| + |h β c| * |mean' - mean|) / (M * β * c) := by
  sorry

theorem length_geometric_inverse_jet (c : ℝ) :
    LengthJet.mul (LengthJet.affine (-c)) (LengthJet.geometric c) = LengthJet.unit := by
  sorry

theorem length_cumulants_add (u v : LengthJet) :
    (LengthJet.mul u v).second = u.second + v.second ∧
    (LengthJet.mul u v).third = u.third + v.third := by
  sorry

theorem length_family_jet (β c : ℝ) :
    (LengthJet.family β c).n = β ∧
    (LengthJet.family β c).second = c ^ 2 - h β c ^ 2 ∧
    (LengthJet.family β c).third = 2 * (c ^ 3 + h β c ^ 3) := by
  sorry

theorem root_length_jet_moments (M : ℕ) (β c : ℝ) :
    (rootLengthJet β c M).n = meanLength M β ∧
    (rootLengthJet β c M).second = secondLength M β c ∧
    (rootLengthJet β c M).third = thirdLength M β c := by
  sorry

theorem length_discriminant {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    2 * thirdLength M β c / meanLength M β -
      3 * (secondLength M β c / meanLength M β) ^ 2 = β ^ 2 := by
  sorry

theorem length_beta_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverLengthBeta (meanLength M β) (secondLength M β c) (thirdLength M β c) = β := by
  sorry

theorem length_c_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverLengthC (meanLength M β) (secondLength M β c) (thirdLength M β c) = c := by
  sorry

theorem ancestor_length_inverse {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (c : ℝ) :
    recoverAncestorLength (meanLength M β) (secondLength M β c) (thirdLength M β c) = M := by
  sorry

theorem length_fibres {M L β γ c k : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hβ : 0 < β) (hγ : 0 < γ) :
    lengthObservable M β c = lengthObservable L γ k ↔ M = L ∧ β = γ ∧ c = k := by
  sorry

theorem indel_c_pos {birth death : ℝ} (hb : 0 < birth) : 0 < indelC birth death := by
  sorry

theorem scaled_indel_inverse (birth death : ℝ) :
    recoverBirth (indelBeta birth death) (indelC birth death) = birth ∧
    recoverDeath (indelBeta birth death) (indelC birth death) = death := by
  sorry

theorem critical_indel_inverse (rate : ℝ) :
    indelBeta rate rate = 1 ∧ indelC rate rate = rate ∧
    recoverBirth 1 rate = rate ∧ recoverDeath 1 rate = rate := by
  sorry

theorem joint_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β γ c k d e : ℝ} {p q : α → ℝ}
    (hroot : 0 < root.length) (hroot' : 0 < root'.length)
    (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root β c p d = jointRootObservable root' γ k q e ↔
      root.length = root'.length ∧ β = γ ∧ c = k ∧ p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  sorry

theorem all_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) {β γ c k d e : ℝ} {p q : α → ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) (he : 0 < e)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root β c p d = jointRootObservable root' γ k q e ↔
      (root = [] ∧ root' = []) ∨
      (0 < root.length ∧ root.length = root'.length ∧ β = γ ∧ c = k ∧ p = q ∧
        (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
        (d = e ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ)))) := by
  sorry

theorem joint_scaled_root_fibres {α : Type*} [Fintype α] [DecidableEq α]
    (root root' : List α) (birth death substitution birth' death' substitution' : ℝ)
    (p q : α → ℝ) (hroot : 0 < root.length) (hroot' : 0 < root'.length)
    (hb : 0 < birth) (hb' : 0 < birth')
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hsum : ∑ i, p i = 1) :
    jointRootObservable root (indelBeta birth death) (indelC birth death) p
        (Real.exp (-(death + substitution))) =
      jointRootObservable root' (indelBeta birth' death') (indelC birth' death') q
        (Real.exp (-(death' + substitution'))) ↔
      root.length = root'.length ∧ birth = birth' ∧ death = death' ∧ p = q ∧
      (fun i => (countSymbol i root : ℝ)) = (fun i => (countSymbol i root' : ℝ)) ∧
      (substitution = substitution' ∨ pointMass root.length p (fun i => (countSymbol i root : ℝ))) := by
  sorry

theorem count_family_jet (c p u : ℝ) :
    (countFamilyJet c p u).n = u + c * p ∧
    (countFamilyJet c p u).second = (c * p) ^ 2 - u ^ 2 ∧
    (countFamilyJet c p u).third = 2 * (u ^ 3 + (c * p) ^ 3) := by
  sorry

theorem root_count_jet_moments {α : Type*} [DecidableEq α]
    (i : α) (β c p d : ℝ) (root : List α) :
    (rootCountJet i β c p d root).n =
      meanCount root.length (countSymbol i root) β c p d ∧
    (rootCountJet i β c p d root).second =
      secondCount root.length (countSymbol i root) β c p d ∧
    (rootCountJet i β c p d root).third =
      thirdCount root.length (countSymbol i root) β c p d := by
  sorry

theorem no_birth_root_observable {α : Type*} [DecidableEq α]
    (i : α) (β p d : ℝ) (root : List α) :
    noBirthRootObservable i β p d root =
      noBirthObservable root.length (countSymbol i root) β p d := by
  sorry

theorem no_birth_mean (M a β p d : ℝ) :
    meanCount M a β 0 p d = M * (β - d) * p + a * d := by
  sorry

theorem no_birth_spread (M a β p d : ℝ) :
    noBirthSpread M (noBirthObservable M a β p d) = a * (M - a) * d ^ 2 := by
  sorry

theorem no_birth_skew (M a β p d : ℝ) :
    noBirthSkew M (noBirthObservable M a β p d) =
      noBirthSpread M (noBirthObservable M a β p d) * (M - 2 * a) * d := by
  sorry

theorem no_birth_discriminant (M a β p d : ℝ) :
    noBirthSkew M (noBirthObservable M a β p d) ^ 2 +
      4 * noBirthSpread M (noBirthObservable M a β p d) ^ 3 =
    (M * noBirthSpread M (noBirthObservable M a β p d) * d) ^ 2 := by
  sorry

theorem no_birth_spread_zero_iff {M a β p d : ℝ} (hd : 0 < d) :
    noBirthSpread M (noBirthObservable M a β p d) = 0 ↔ a = 0 ∨ a = M := by
  sorry

theorem no_birth_spread_pos_iff {M a β p d : ℝ}
    (ha : 0 ≤ a) (haM : a ≤ M) (hd : 0 < d) :
    0 < noBirthSpread M (noBirthObservable M a β p d) ↔ 0 < a ∧ a < M := by
  sorry

theorem no_birth_decay_inverse {M a d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d) (β p : ℝ) :
    recoverNoBirthDecay M (noBirthObservable M a β p d) = d := by
  sorry

theorem no_birth_count_inverse {M a d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d) (β p : ℝ) :
    recoverNoBirthCount M (noBirthObservable M a β p d) = a := by
  sorry

theorem no_birth_composition_inverse {M a β d : ℝ}
    (hM : 0 < M) (ha : 0 < a) (haM : a < M) (hd : 0 < d)
    (hβd : β ≠ d) (p : ℝ) :
    recoverNoBirthComposition M β (noBirthObservable M a β p d) = p := by
  sorry

theorem no_birth_no_reset (M a β p : ℝ) :
    noBirthObservable M a β p β = (a * β, -a * β ^ 2, 2 * a * β ^ 3) := by
  sorry

theorem no_birth_family_pgf (β d r z : ℝ) :
    familyPgf β 0 d r z = 1 - β + (β - d) * r + d * z := by
  sorry

theorem no_birth_no_reset_pgf (a b : ℕ) (β p q s w : ℝ) :
    projectedPgf a b β 0 p β s w = projectedPgf a b β 0 q β s w := by
  sorry

theorem no_birth_endpoint_pgf (M : ℕ) (β p d s w : ℝ) :
    projectedPgf 0 M β 0 p d s w =
      (1 + β * s + ((β - d) * p) * w) ^ M ∧
    projectedPgf M 0 β 0 p d s w =
      (1 + β * s + ((β - d) * p + d) * w) ^ M := by
  sorry

theorem no_birth_endpoint_cumulants {M a : ℝ} (ha : a = 0 ∨ a = M) (β p d : ℝ) :
    M * secondCount M a β 0 p d + meanCount M a β 0 p d ^ 2 = 0 ∧
    M ^ 2 * thirdCount M a β 0 p d - 2 * meanCount M a β 0 p d ^ 3 = 0 := by
  sorry

theorem no_birth_endpoint_equal {M a b β p q d e : ℝ} (hM : 0 < M)
    (ha : a = 0 ∨ a = M) (hb : b = 0 ∨ b = M)
    (hu : meanCount M a β 0 p d = meanCount M b β 0 q e) :
    noBirthObservable M a β p d = noBirthObservable M b β q e := by
  sorry

theorem no_birth_fibres {M a b β p q d e : ℝ}
    (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) (hb : 0 ≤ b) (hbM : b ≤ M)
    (hd : 0 < d) (he : 0 < e) :
    noBirthObservable M a β p d = noBirthObservable M b β q e ↔
      (0 < a ∧ a < M ∧ d = e ∧ a = b ∧ (p = q ∨ d = β)) ∨
      ((a = 0 ∨ a = M) ∧ (b = 0 ∨ b = M) ∧
        meanCount M a β 0 p d = meanCount M b β 0 q e) := by
  sorry

theorem no_birth_mixed_alphabet_fibres {α : Type*} {M β d e : ℝ}
    (a b p q : α → ℝ) (hM : 0 < M)
    (ha : ∀ i, 0 ≤ a i) (haM : ∀ i, a i < M)
    (hb : ∀ i, 0 ≤ b i) (hbM : ∀ i, b i < M)
    (hinterior : ∃ i, 0 < a i) (hd : 0 < d) (he : 0 < e) :
    (∀ i, noBirthObservable M (a i) β (p i) d =
      noBirthObservable M (b i) β (q i) e) ↔
    d = e ∧ a = b ∧ (p = q ∨ d = β) := by
  sorry

end TkfCompositionChallenge
