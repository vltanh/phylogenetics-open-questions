module

public import Mathlib

@[expose] public section

noncomputable section

-- BEGIN COPIED DEFINITIONS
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

namespace RateVariation
noncomputable def entropySecant (A B : ℝ) : ℝ :=
  (B * Real.log B - A * Real.log A) / (B - A)
end RateVariation
-- END COPIED DEFINITIONS

namespace RateVariationChallenge
open RateVariation Set

theorem recover_summarize (f : Counts) : recover (summarize f) = f := by
  sorry

theorem summarize_recover (s : Summary) : summarize (recover s) = s := by
  sorry

theorem joint_symmetric (ω : ℝ) (f : Counts) : (joint ω f).transpose = joint ω f := by
  sorry

theorem joint_row_sums (ω : ℝ) (f : Counts) :
    (∀ i : Fin 4, ∑ j : Fin 4, joint ω f i j =
      if i = 0 ∨ i = 1 then ω / 2 else (1 - ω) / 2) := by
  sorry

theorem tk4_block_trace (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.oddDiag₁ + q.oddDiag₂ ω = q.evenDecay ω + 4 * q.z := by
  sorry

theorem tk4_block_difference (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.oddDiag₂ ω - q.oddDiag₁ = (2 * ω - 1) * q.evenDecay ω := by
  sorry

theorem tk4_mean_distance (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.meanDistance ω =
      (q.oddDiag₁ + q.oddDiag₂ ω +
        (8 * ω * (1 - ω) - 1) * q.evenDecay ω) / 4 := by
  sorry

theorem tk4_stationary_mean (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.meanDistance ω = 2 * ω * (q.x + q.y) + q.z := by
  sorry

theorem inverseOdd_difference {«λ₁» «λ₂» x₁ x₂ m₁ m₂ : ℝ}
    (hEigen : «λ₁» ≠ «λ₂») :
    inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₂ - inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₁ =
      (x₂ - x₁) * (m₁ - m₂) / («λ₁» - «λ₂») := by
  sorry

theorem inverseOdd_trace {«λ₁» «λ₂» x₁ x₂ m₁ m₂ : ℝ}
    (hEigen : «λ₁» ≠ «λ₂») (htrace : m₁ + m₂ = «λ₁» + «λ₂») :
    inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₁ + inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₂ = x₁ + x₂ := by
  sorry

theorem gammaInverse_forward {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    gammaInverse α (gammaForward α x) = x := by
  sorry

theorem gammaForward_inverse {α «λ» : ℝ} (hα : 0 < α) (hEigen : 0 < «λ») :
    gammaForward α (gammaInverse α «λ») = «λ» := by
  sorry

theorem gammaForward_bounds {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < gammaForward α x ∧ gammaForward α x < 1 := by
  sorry

theorem gammaForward_strictAnti {α x y : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (hxy : x < y) : gammaForward α y < gammaForward α x := by
  sorry

theorem gammaInverse_eq_decay (α «λ» : ℝ) :
    gammaInverse α «λ» = decay (-Real.log «λ») (1 / α) := by
  sorry

theorem decay_forward {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    decay (-Real.log (gammaForward α x)) (1 / α) = x := by
  sorry

theorem complementaryRate_nonneg_iff {a b c r : ℝ} (hr : 0 < r) :
    0 ≤ complementaryRate a b c r ↔ admissible a b c r := by
  sorry

theorem known_shape_distance (p : SpectralTK4) {α : ℝ} (hα : 0 < α)
    (h₀ : 0 ≤ p.x₀) (h₁ : 0 ≤ p.x₁) (h₂ : 0 ≤ p.x₂) :
    correctedDistance p.ω (-Real.log (gammaForward α p.x₁))
      (-Real.log (gammaForward α p.x₂)) (-Real.log (gammaForward α p.x₀)) (1 / α) =
      p.meanDistance := by
  sorry

theorem jc_joint_reconstruction («λ» : ℝ) : joint (1 / 2) (jcCounts «λ») = jcJoint «λ» := by
  sorry

theorem jc_summary («λ» : ℝ) :
    summarize (jcCounts «λ») =
      ⟨5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8⟩ := by
  sorry

theorem jc_same_observation {α «λ» : ℝ} (hα : 0 < α) (hEigen : 0 < «λ») :
    gammaForward α ((4 / 3 : ℝ) * jcDistance α «λ») = «λ» := by
  sorry

theorem entropySecant_equal_center {A B : ℝ} (hA : 1 < A) (hAB : A < B) :
    entropySecant 1 (A + B - 1) < entropySecant A B := by
  sorry

theorem entropySecant_one_mono {C D : ℝ} (hC : 1 < C) (hCD : C ≤ D) :
    entropySecant 1 C ≤ entropySecant 1 D := by
  sorry

theorem entropySecant_strict {A B C : ℝ} (hA : 1 < A) (hAB : A < B)
    (hC : 1 < C) (hbound : C ≤ A + B - 1) :
    entropySecant 1 C < entropySecant A B := by
  sorry

theorem exp_sub_one_pos {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    0 < Real.exp (q * r) - 1 := by
  sorry

theorem expRatio_hasDerivAt {q c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (expRatio q c)
      ((q * Real.exp (q * r) * (Real.exp (c * r) - 1) -
        (Real.exp (q * r) - 1) * (c * Real.exp (c * r))) /
          (Real.exp (c * r) - 1) ^ 2) r := by
  sorry

theorem expRatio_derivative_neg {q c r : ℝ}
    (hq : 0 < q) (hqc : q < c) (hr : 0 < r) :
    deriv (expRatio q c) r < 0 := by
  sorry

theorem expRatio_strictAntiOn {q c : ℝ} (hq : 0 < q) (hqc : q < c) :
    StrictAntiOn (expRatio q c) (Ioi 0) := by
  sorry

theorem admissible_iff_ratio_sum {a b c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    admissible a b c r ↔ 1 ≤ expRatio a c r + expRatio b c r := by
  sorry

theorem admissible_downward {a b c r s : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : 0 < r) (hrs : r ≤ s) (hs : admissible a b c s) :
    admissible a b c r := by
  sorry

theorem shapeRatio_hasDerivAt {a b c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (shapeRatio a b c)
      (((b * Real.exp (b * r) - a * Real.exp (a * r)) *
          (Real.exp (c * r) - 1) -
        (Real.exp (b * r) - Real.exp (a * r)) * (c * Real.exp (c * r))) /
          (Real.exp (c * r) - 1) ^ 2) r := by
  sorry

theorem shapeRatio_derivative_pos {a b c r : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : admissible a b c r) :
    0 < deriv (shapeRatio a b c) r := by
  sorry

theorem shapeRatio_strict {a b c r s : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : admissible a b c r) (hs : admissible a b c s)
    (hrs : r < s) : shapeRatio a b c r < shapeRatio a b c s := by
  sorry

theorem fitsShape_unique {ω D Δ a b c r s : ℝ}
    (hω : 2 * ω - 1 ≠ 0) (hΔ : 0 < Δ)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hr : fitsShape ω D Δ a b c r) (hs : fitsShape ω D Δ a b c s) : r = s := by
  sorry

theorem forward_inverse_exponential {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    Real.exp ((-Real.log (gammaForward α x)) * (1 / α)) = 1 + x / α := by
  sorry

theorem spectral_fits (p : SpectralTK4) {α : ℝ} (hα : 0 < α) (hp : p.valid) :
    fitsShape p.ω
      (p.direction * (gammaForward α p.x₁ - gammaForward α p.x₂))
      (gammaForward α p.x₁ - gammaForward α p.x₂)
      (-Real.log (gammaForward α p.x₁)) (-Real.log (gammaForward α p.x₂))
      (-Real.log (gammaForward α p.x₀)) (1 / α) := by
  sorry

theorem spectral_log_domain (p : SpectralTK4) {α : ℝ} (hα : 0 < α) (hp : p.valid) :
    0 < -Real.log (gammaForward α p.x₁) ∧
    -Real.log (gammaForward α p.x₁) < -Real.log (gammaForward α p.x₂) ∧
    0 < -Real.log (gammaForward α p.x₀) ∧
    0 < gammaForward α p.x₁ - gammaForward α p.x₂ := by
  sorry

theorem finite_shape_unique {ω D Δ a b c α β : ℝ}
    (hω : 2 * ω - 1 ≠ 0) (hΔ : 0 < Δ)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hα : fitsShape ω D Δ a b c (1 / α))
    (hβ : fitsShape ω D Δ a b c (1 / β)) : α = β := by
  sorry

theorem spectral_shape_unique (p : SpectralTK4) {α β : ℝ}
    (hα : 0 < α) (hp : p.valid) (hω : 2 * p.ω - 1 ≠ 0)
    (hβ : fitsShape p.ω
      (p.direction * (gammaForward α p.x₁ - gammaForward α p.x₂))
      (gammaForward α p.x₁ - gammaForward α p.x₂)
      (-Real.log (gammaForward α p.x₁)) (-Real.log (gammaForward α p.x₂))
      (-Real.log (gammaForward α p.x₀)) (1 / β)) : α = β := by
  sorry

theorem balanced_exact_witness :
    jcDistance 1 (1 / 4) = 9 / 4 ∧ jcDistance 2 (1 / 4) = 3 / 2 ∧
    jcDistance 1 (1 / 4) ≠ jcDistance 2 (1 / 4) ∧
    gammaForward 1 ((4 / 3 : ℝ) * jcDistance 1 (1 / 4)) = 1 / 4 ∧
    gammaForward 2 ((4 / 3 : ℝ) * jcDistance 2 (1 / 4)) = 1 / 4 ∧
    summarize (jcCounts (1 / 4)) = ⟨15 / 32, 15 / 32, 15 / 32, 15 / 32⟩ := by
  sorry

theorem boundary_same_observation {ω α «λ» : ℝ} (hω : ω ≠ 1)
    (hα : 0 < α) (hEigen : 0 < «λ») :
    (boundaryRates ω α «λ»).evenDecay ω = gammaInverse α «λ» ∧
    gammaForward α ((boundaryRates ω α «λ»).evenDecay ω) = «λ» ∧
    (boundaryRates ω α «λ»).meanDistance ω = boundaryDistance ω α «λ» := by
  sorry

theorem boundary_fits_all {ω Δ c r : ℝ} (hr : 0 < r) :
    fitsShape ω ((2 * ω - 1) * Δ) Δ 0 c c r := by
  sorry

theorem boundary_distance_witness {ω : ℝ} (hω : 0 < ω) (hω' : ω < 1) :
    boundaryDistance ω 1 (1 / 4) = 6 * ω * (1 - ω) ∧
    boundaryDistance ω 2 (1 / 4) = 4 * ω * (1 - ω) ∧
    boundaryDistance ω 1 (1 / 4) ≠ boundaryDistance ω 2 (1 / 4) := by
  sorry

end RateVariationChallenge
