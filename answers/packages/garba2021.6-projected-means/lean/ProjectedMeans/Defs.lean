import Mathlib

/-! Definitions shared, verbatim, with the independent Palomar Challenge.

The finite covariance domain is the usual multiplicative four-point and triangle
description of four-leaf forest correlations. `CompatibleScore` exposes exactly
the two standard matrix-geometric facts used in the obstruction: permutation
invariance and the commuting spectral formula. Neither a minimum, nonuniqueness,
nor a derivative is an assumption of this interface.
-/

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ProjectedMeans

@[ext] structure Quad where
  ab : ℝ
  ac : ℝ
  ad : ℝ
  bc : ℝ
  bd : ℝ
  cd : ℝ

def pattern (x y z : ℝ) : Quad := ⟨x, y, z, z, y, x⟩

def bounds (q : Quad) : Prop :=
  0 ≤ q.ab ∧ q.ab < 1 ∧ 0 ≤ q.ac ∧ q.ac < 1 ∧
  0 ≤ q.ad ∧ q.ad < 1 ∧ 0 ≤ q.bc ∧ q.bc < 1 ∧
  0 ≤ q.bd ∧ q.bd < 1 ∧ 0 ≤ q.cd ∧ q.cd < 1

def triple (x y z : ℝ) : Prop := x * y ≤ z ∧ x * z ≤ y ∧ y * z ≤ x

def triangles (q : Quad) : Prop :=
  triple q.ab q.ac q.bc ∧ triple q.ab q.ad q.bd ∧
  triple q.ac q.ad q.cd ∧ triple q.bc q.bd q.cd

def minTwice (p q r : ℝ) : Prop :=
  (p = q ∧ p ≤ r) ∨ (p = r ∧ p ≤ q) ∨ (q = r ∧ q ≤ p)

def fourPoint (q : Quad) : Prop :=
  minTwice (q.ab * q.cd) (q.ac * q.bd) (q.ad * q.bc)

def WaldQuad (q : Quad) : Prop := bounds q ∧ triangles q ∧ fourPoint q

/-- Relabelling by (a b)(c d). -/
def flip₁ (q : Quad) : Quad := ⟨q.ab, q.bd, q.bc, q.ad, q.ac, q.cd⟩

/-- Relabelling by (a c)(b d). -/
def flip₂ (q : Quad) : Quad := ⟨q.cd, q.ac, q.bc, q.ad, q.bd, q.ab⟩

/-- Relabelling by (b c), which exchanges the two observations. -/
def exchange (q : Quad) : Quad := ⟨q.ac, q.ab, q.ad, q.bc, q.cd, q.bd⟩

/-- Relabelling by (b d). This preserves the forest domain, not the target. -/
def rotate (q : Quad) : Quad := ⟨q.ad, q.ac, q.ab, q.cd, q.bd, q.bc⟩

def spectralScore (u v w x y z : ℝ) : ℝ :=
  (Real.log (1 + x + y + z) - u) ^ 2 +
  (Real.log (1 + x - y - z) - v) ^ 2 +
  (Real.log (1 - x + y - z) - v) ^ 2 +
  (Real.log (1 - x - y + z) - w) ^ 2

def starScore (u v w t : ℝ) : ℝ :=
  (Real.log (1 + 3 * t) - u) ^ 2 +
  2 * (Real.log (1 - t) - v) ^ 2 + (Real.log (1 - t) - w) ^ 2

def splitScore (u v w t e : ℝ) : ℝ :=
  (Real.log (1 + 3 * t + e) - u) ^ 2 +
  (Real.log (1 - t + e) - v) ^ 2 +
  (Real.log (1 - t - e) - v) ^ 2 +
  (Real.log (1 - t - e) - w) ^ 2

def starDerivative (u v w t : ℝ) : ℝ :=
  6 * (Real.log (1 + 3 * t) - u) / (1 + 3 * t) -
  4 * (Real.log (1 - t) - v) / (1 - t) -
  2 * (Real.log (1 - t) - w) / (1 - t)

def splitDerivative (u v w t : ℝ) : ℝ :=
  2 * (Real.log (1 + 3 * t) - u) / (1 + 3 * t) -
  2 * (Real.log (1 - t) - w) / (1 - t)

structure CompatibleScore (score : Quad → ℝ) (u v w : ℝ) : Prop where
  flip₁_eq : ∀ q, score (flip₁ q) = score q
  flip₂_eq : ∀ q, score (flip₂ q) = score q
  exchange_eq : ∀ q, score (exchange q) = score q
  spectral_eq : ∀ x y z, WaldQuad (pattern x y z) →
    score (pattern x y z) = spectralScore u v w x y z

def IsMinimizer (score : Quad → ℝ) (q : Quad) : Prop :=
  WaldQuad q ∧ ∀ r, WaldQuad r → score q ≤ score r

def sampleU (a b : ℝ) : ℝ := Real.log (1 + a + 2 * b)
def sampleV (a b : ℝ) : ℝ :=
  (Real.log (1 + a - 2 * b) + Real.log (1 - a)) / 2
def sampleW (a : ℝ) : ℝ := Real.log (1 - a)

/-- Four pendant edge correlations and one internal edge correlation, split ab|cd. -/
def quartetMap (p₁ p₂ p₃ p₄ s : ℝ) : Quad :=
  ⟨p₁ * p₂, p₁ * s * p₃, p₁ * s * p₄,
    p₂ * s * p₃, p₂ * s * p₄, p₃ * p₄⟩

def GlobalMin {α : Type*} (f : α → ℝ) (x : α) : Prop := ∀ y, f x ≤ f y

def covariance (q : Quad) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, q.ab, q.ac, q.ad;
     q.ab, 1, q.bc, q.bd;
     q.ac, q.bc, 1, q.cd;
     q.ad, q.bd, q.cd, 1]

def hadamard : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, 1 / 2, -1 / 2, -1 / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     1 / 2, -1 / 2, -1 / 2, 1 / 2]

end ProjectedMeans
-- END SHARED DEFINITIONS
