import Mathlib

/-! Definitions for the two-source central-leaf NJ theorem.

The five matrix indices 0,1,2,3,4 denote the paper's taxa 1,2,3,4,5.
`NJPair` is the actual Q minimum, with all minimizing pairs permitted.
`SecondJoin` applies that same rule to the actual four-taxon reduction.
`CentralOutput` lists precisely the six possible first-cherry orders for
a five-leaf tree whose unpaired, central leaf is taxon 5.
-/

-- BEGIN SHARED DEFINITIONS
namespace CentralAdmixture

open scoped BigOperators Matrix

noncomputable section

structure Source where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def fourMatrix (a b c d e f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, a, b, c; a, 0, d, e; b, d, 0, f; c, e, f, 0]

def sourceMatrix (s : Source) : Matrix (Fin 4) (Fin 4) ℝ :=
  fourMatrix s.a s.b s.c s.d s.e s.f

def extend (s : Source) (v : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, s.a, s.b, s.c, v 0;
     s.a, 0, s.d, s.e, v 1;
     s.b, s.d, 0, s.f, v 2;
     s.c, s.e, s.f, 0, v 3;
     v 0, v 1, v 2, v 3, 0]

/-- Common pendant offset `h` is allowed, in addition to the linear mixture. -/
def twoWay (s : Source) (t h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  extend s (fun i => h + t * sourceMatrix s 0 i + (1 - t) * sourceMatrix s 1 i)

def Q {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  ((n : ℝ) - 2) * D i j - (∑ k, D i k) - (∑ k, D j k)

def NJPair {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k l, k ≠ l → Q D i j ≤ Q D k l

def reducedDistance (D : Matrix (Fin 5) (Fin 5) ℝ)
    (i j k : Fin 5) : ℝ :=
  (D i k + D j k - D i j) / 2

/-- The reduced matrix is ordered `(k,l,5,u)`, where `u` joins `i,j`.
Choosing `k,l` or its complementary pair `5,u` gives the same quartet. -/
def reducedMatrix (D : Matrix (Fin 5) (Fin 5) ℝ) (i j k l : Fin 5) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fourMatrix (D k l) (D k 4) (reducedDistance D i j k)
    (D l 4) (reducedDistance D i j l) (reducedDistance D i j 4)

def SecondJoin (D : Matrix (Fin 5) (Fin 5) ℝ) (i j k l : Fin 5) : Prop :=
  NJPair (reducedMatrix D i j k l) 0 1

def Trace (D : Matrix (Fin 5) (Fin 5) ℝ) (i j k l : Fin 5) : Prop :=
  NJPair D i j ∧ SecondJoin D i j k l

inductive Pairing where
  | p12
  | p13
  | p14
  deriving DecidableEq, Fintype

def score (s : Source) : Pairing → ℝ
  | .p12 => s.a + s.f
  | .p13 => s.b + s.e
  | .p14 => s.c + s.d

def SourceOptimal (s : Source) (p : Pairing) : Prop :=
  ∀ r, score s p ≤ score s r

def SourceUnique (s : Source) (p : Pairing) : Prop :=
  ∀ r, r ≠ p → score s p < score s r

def CentralOutput (D : Matrix (Fin 5) (Fin 5) ℝ) : Pairing → Prop
  | .p12 => Trace D 0 1 2 3 ∨ Trace D 2 3 0 1
  | .p13 => Trace D 0 2 1 3 ∨ Trace D 1 3 0 2
  | .p14 => Trace D 0 3 1 2 ∨ Trace D 1 2 0 3

/-- Strict Q minimum up to the unavoidable symmetry of an unordered pair. -/
def StrictNJPair {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ k l, k ≠ l → (k, l) ≠ (i, j) → (k, l) ≠ (j, i) →
    Q D i j < Q D k l

def StrictMetric {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, D i i = 0) ∧ (∀ i j, D i j = D j i) ∧
  (∀ i j, i ≠ j → 0 < D i j) ∧
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i j < D i k + D k j)

def threeSource : Source := ⟨23, 28, 37, 50, 24, 28⟩

/-- Uniform three-parent mixture of the first three original taxa. -/
def threeWay : Matrix (Fin 5) (Fin 5) ℝ :=
  extend threeSource (fun i =>
    (sourceMatrix threeSource 0 i + sourceMatrix threeSource 1 i +
      sourceMatrix threeSource 2 i) / 3)

def scaledThreeSource (c : ℝ) : Source :=
  ⟨23 * c, 28 * c, 37 * c, 50 * c, 24 * c, 28 * c⟩

/-- Positive rescaling and a common fifth-taxon pendant extension. -/
def threeWayFamily (c h : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  extend (scaledThreeSource c) (fun i => h +
    (sourceMatrix (scaledThreeSource c) 0 i +
     sourceMatrix (scaledThreeSource c) 1 i +
     sourceMatrix (scaledThreeSource c) 2 i) / 3)

end

end CentralAdmixture
-- END SHARED DEFINITIONS
