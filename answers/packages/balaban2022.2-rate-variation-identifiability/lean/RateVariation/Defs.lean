module

public import Mathlib

@[expose] public section

noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RateVariation

/-- Source order: AC, AG, AT, CG. These are population mismatch probabilities. -/
@[ext] structure Summary where
  ac : ℝ
  ag : ℝ
  «at» : ℝ
  cg : ℝ

/-- The four disjoint substitution classes in NSB equations (10)--(11). -/
@[ext] structure Counts where
  p : ℝ
  r : ℝ
  q₁ : ℝ
  q₂ : ℝ

def Counts.total (f : Counts) : ℝ := f.p + f.r + f.q₁ + f.q₂

def summarize (f : Counts) : Summary :=
  ⟨f.total - f.r / 2, f.total - f.p / 2,
    f.total - f.q₁, f.total - f.q₂⟩

def recover (s : Summary) : Counts :=
  ⟨(-6 * s.ag + 4 * s.ac + 2 * s.«at» + 2 * s.cg) / 5,
    (4 * s.ag - 6 * s.ac + 2 * s.«at» + 2 * s.cg) / 5,
    (2 * s.ag + 2 * s.ac - 4 * s.«at» + s.cg) / 5,
    (2 * s.ag + 2 * s.ac + s.«at» - 4 * s.cg) / 5⟩

def sameAT (ω : ℝ) (f : Counts) : ℝ := ω - f.q₁ - (f.p + f.r) / 2
def sameCG (ω : ℝ) (f : Counts) : ℝ := 1 - ω - f.q₂ - (f.p + f.r) / 2

/-- A,T,C,G order; symmetric and invariant under complementation by construction. -/
def joint (ω : ℝ) (f : Counts) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![sameAT ω f / 2, f.q₁ / 2, f.r / 4, f.p / 4;
     f.q₁ / 2, sameAT ω f / 2, f.p / 4, f.r / 4;
     f.r / 4, f.p / 4, sameCG ω f / 2, f.q₂ / 2;
     f.p / 4, f.r / 4, f.q₂ / 2, sameCG ω f / 2]

def odd₁ (ω : ℝ) (f : Counts) : ℝ := (sameAT ω f - f.q₁) / ω
def odd₂ (ω : ℝ) (f : Counts) : ℝ := (sameCG ω f - f.q₂) / (1 - ω)
def evenEigenvalue (ω : ℝ) (f : Counts) : ℝ :=
  1 - (f.p + f.r) / (2 * ω * (1 - ω))

/-- Scaled TK4 rates: A→C, A→G, and the common complementary rate. -/
@[ext] structure Rates where
  x : ℝ
  y : ℝ
  z : ℝ

def Rates.evenDecay (q : Rates) (ω : ℝ) : ℝ := (q.x + q.y) / (1 - ω)
def Rates.oddDiag₁ (q : Rates) : ℝ := q.x + q.y + 2 * q.z
def Rates.oddDiag₂ (q : Rates) (ω : ℝ) : ℝ :=
  (ω / (1 - ω)) * (q.x + q.y) + 2 * q.z
def Rates.meanDistance (q : Rates) (ω : ℝ) : ℝ :=
  ω * (q.x + q.y + q.z) + (1 - ω) * ((ω / (1 - ω)) * (q.x + q.y) + q.z)

/-- The diagonal of the inverse matrix function, obtained by interpolation
at the two distinct odd eigenvalues. -/
def inverseOddDiag («λ₁» «λ₂» x₁ x₂ m : ℝ) : ℝ :=
  x₁ + (x₂ - x₁) * («λ₁» - m) / («λ₁» - «λ₂»)

/-- Gamma(shape, rate=shape) Laplace transform at a nonnegative decay. -/
def gammaForward (α x : ℝ) : ℝ := Real.exp (-α * Real.log (1 + x / α))

/-- Negative inverse Laplace transform; meaningful for α>0 and 0<λ≤1. -/
def gammaInverse (α «λ» : ℝ) : ℝ := α * (Real.exp (-Real.log «λ» / α) - 1)

/-- Inverse-shape coordinates r=1/α and a=-log λ avoid real-power conventions. -/
def decay (a r : ℝ) : ℝ := (Real.exp (a * r) - 1) / r

def expRatio (q c r : ℝ) : ℝ :=
  (Real.exp (q * r) - 1) / (Real.exp (c * r) - 1)

def shapeRatio (a b c r : ℝ) : ℝ :=
  (Real.exp (b * r) - Real.exp (a * r)) / (Real.exp (c * r) - 1)

def admissible (a b c r : ℝ) : Prop :=
  0 < r ∧ Real.exp (c * r) + 1 ≤ Real.exp (a * r) + Real.exp (b * r)

def complementaryRate (a b c r : ℝ) : ℝ :=
  (decay a r + decay b r - decay c r) / 4

def correctedDistance (ω a b c r : ℝ) : ℝ :=
  (decay a r + decay b r + (8 * ω * (1 - ω) - 1) * decay c r) / 4

/-- D is the observed odd-block diagonal difference, Δ its positive eigenvalue gap.
The equality is exactly equality of the two complementary rates after inversion. -/
def fitsShape (ω D Δ a b c r : ℝ) : Prop :=
  admissible a b c r ∧
    D * (Real.exp (b * r) - Real.exp (a * r)) =
      (2 * ω - 1) * Δ * (Real.exp (c * r) - 1)

/-- A spectral TK4 observation records the common-rate relation before mixing.
The spectral relation is a verifiable algebraic constraint, not a monotonicity premise. -/
structure SpectralTK4 where
  ω : ℝ
  x₀ : ℝ
  x₁ : ℝ
  x₂ : ℝ
  direction : ℝ

def SpectralTK4.valid (p : SpectralTK4) : Prop :=
  0 < p.ω ∧ p.ω < 1 ∧ 0 < p.x₀ ∧ 0 < p.x₁ ∧ p.x₁ < p.x₂ ∧
  p.x₀ ≤ p.x₁ + p.x₂ ∧
  p.direction * (p.x₂ - p.x₁) = (2 * p.ω - 1) * p.x₀

def SpectralTK4.meanDistance (p : SpectralTK4) : ℝ :=
  (p.x₁ + p.x₂ + (8 * p.ω * (1 - p.ω) - 1) * p.x₀) / 4

/-- JC joint distribution with stationary frequencies one quarter. -/
def jcJoint («λ» : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = j then (1 + 3 * «λ») / 16 else (1 - «λ») / 16

def jcCounts («λ» : ℝ) : Counts :=
  ⟨(1 - «λ») / 4, (1 - «λ») / 4, (1 - «λ») / 8, (1 - «λ») / 8⟩

def jcDistance (α «λ» : ℝ) : ℝ := (3 / 4 : ℝ) * gammaInverse α «λ»

/-- Reducible TK4 boundary: only the A↔C and T↔G cross rates are nonzero. -/
def boundaryRates (ω α «λ» : ℝ) : Rates := ⟨(1 - ω) * gammaInverse α «λ», 0, 0⟩

def boundaryDistance (ω α «λ» : ℝ) : ℝ := 2 * ω * (1 - ω) * gammaInverse α «λ»

end RateVariation
-- END SHARED DEFINITIONS
