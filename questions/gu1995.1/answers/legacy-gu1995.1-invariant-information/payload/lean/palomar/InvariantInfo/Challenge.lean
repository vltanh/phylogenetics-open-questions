/-!
Independent Palomar challenge. This imports Mathlib only, with a literal snapshot of
canonical definitions. The intentional theorem holes are confined to this module.
Do not import the solution library here. Source-reviewed draft, not compiled.
-/
import Mathlib

/-!
Canonical definitions. No theorem or asymptotic expansion is a field of a definition.
`shape t = exp (-t)` lets every small-shape limit use `atTop`.
-/

open scoped BigOperators

namespace InvariantInfo

noncomputable def shape (t : ℝ) : ℝ := Real.exp (-t)

noncomputable def logScale (s t : ℝ) : ℝ := t + Real.log (s + shape t)

/-- Deficit of the Laplace transform of Gamma(alpha, rate=alpha). -/
noncomputable def deficit (s alpha : ℝ) : ℝ :=
  1 - Real.exp (-alpha * Real.log (1 + s / alpha))

/-- The actual derivative of `deficit s` with respect to shape, in log coordinates. -/
noncomputable def slope (s t : ℝ) : ℝ :=
  Real.exp (-shape t * logScale s t) *
    (logScale s t - s / (s + shape t))

noncomputable def gammaDeficit (s t : ℝ) : ℝ := deficit s (shape t)

section Finite
variable {ι : Type*} [Fintype ι]

noncomputable def mass (q : ι → ℝ) : ℝ := ∑ i, q i
noncomputable def slopeSum (d : ι → ℝ) : ℝ := ∑ i, d i
noncomputable def slopeEnergy (q d : ι → ℝ) : ℝ := ∑ i, (d i)^2 / q i

noncomputable def wedge (q d : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, (q i * d j - q j * d i)^2 / (q i * q j)

/-- Fisher entries obtained from the constant class and every nonconstant class. -/
noncomputable def fisherWW (w : ℝ) (q : ι → ℝ) : ℝ :=
  (mass q)^2 / (1 - w * mass q) + ∑ i, (q i)^2 / (w * q i)

noncomputable def fisherWA (w : ℝ) (q d : ι → ℝ) : ℝ :=
  w * mass q * slopeSum d / (1 - w * mass q) +
    ∑ i, q i * (w * d i) / (w * q i)

noncomputable def fisherAA (w : ℝ) (q d : ι → ℝ) : ℝ :=
  (w * slopeSum d)^2 / (1 - w * mass q) +
    ∑ i, (w * d i)^2 / (w * q i)

/-- The Schur complement for estimating w (equivalently theta=1-w). -/
noncomputable def efficientInfo (w : ℝ) (q d : ι → ℝ) : ℝ :=
  fisherWW w q - (fisherWA w q d)^2 / fisherAA w q d

noncomputable def closedInfo (w : ℝ) (q d : ι → ℝ) : ℝ :=
  wedge q d / (w * (slopeEnergy q d - w * wedge q d))

noncomputable def leadingConstant (a b : ι → ℝ) : ℝ :=
  (∑ i, (b i)^2 / a i) - (∑ i, b i)^2 / (∑ i, a i)

end Finite

section Spectral
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def spectralProb (M : ι → κ → ℝ) (s : κ → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => ∑ j, M i j * gammaDeficit (s j) t

noncomputable def spectralSlope (M : ι → κ → ℝ) (s : κ → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => ∑ j, M i j * slope (s j) t

noncomputable def spectralLeading (M : ι → κ → ℝ) : ι → ℝ :=
  fun i => ∑ j, M i j

noncomputable def spectralIntercept (M : ι → κ → ℝ) (s : κ → ℝ) : ι → ℝ :=
  fun i => ∑ j, M i j * Real.log (s j)

end Spectral

/-- Column order: pair distances 12,13,23 and total pendant length. -/
noncomputable def jcMatrix : Fin 4 → Fin 4 → ℝ :=
  ![![-9/16, 3/16, 3/16, 6/16],
    ![3/16, -9/16, 3/16, 6/16],
    ![3/16, 3/16, -9/16, 6/16],
    ![3/8, 3/8, 3/8, -3/4]]

noncomputable def jcDistances (x y z : ℝ) : Fin 4 → ℝ := ![x+y, x+z, y+z, x+y+z]

noncomputable def logMean (x y z : ℝ) : ℝ :=
  (Real.log (x+y) + Real.log (x+z) + Real.log (y+z)) / 3

noncomputable def jcConstant (x y z : ℝ) : ℝ :=
  3 * ((Real.log (x+y) - logMean x y z)^2 +
       (Real.log (x+z) - logMean x y z)^2 +
       (Real.log (y+z) - logMean x y z)^2) +
  (18/5 : ℝ) * (Real.log (x+y+z) - logMean x y z)^2

def equalityClass (a b c : Fin 4) : Fin 5 :=
  if a = b then (if b = c then 0 else 1)
  else if a = c then 2 else if b = c then 3 else 4

noncomputable def classMultiplicity : Fin 5 → ℝ := ![4,12,12,12,24]

noncomputable def jcTransition (u : ℝ) (a b : Fin 4) : ℝ :=
  if a = b then (1+3*u)/4 else (1-u)/4

noncomputable def rawTripod (u v z : ℝ) (a b c : Fin 4) : ℝ :=
  ∑ r : Fin 4, (1/4 : ℝ)*jcTransition u r a*jcTransition v r b*jcTransition z r c

noncomputable def jcClassPolynomial (u v z : ℝ) : Fin 5 → ℝ :=
  ![(1+3*u*v+3*u*z+3*v*z+6*u*v*z)/16,
    (3/16 : ℝ)*(1+3*u*v-u*z-v*z-2*u*v*z),
    (3/16 : ℝ)*(1+3*u*z-u*v-v*z-2*u*v*z),
    (3/16 : ℝ)*(1+3*v*z-u*v-u*z-2*u*v*z),
    (3/8 : ℝ)*(1-u*v-u*z-v*z+2*u*v*z)]

/-- Linear polynomial in the four Laplace values for the three pair distances and total. -/
noncomputable def jcLaplaceLaw (g : Fin 4 → ℝ) : Fin 5 → ℝ :=
  ![(1+3*g 0+3*g 1+3*g 2+6*g 3)/16,
    (3/16 : ℝ)*(1+3*g 0-g 1-g 2-2*g 3),
    (3/16 : ℝ)*(1+3*g 1-g 0-g 2-2*g 3),
    (3/16 : ℝ)*(1+3*g 2-g 0-g 1-2*g 3),
    (3/8 : ℝ)*(1-g 0-g 1-g 2+2*g 3)]

/-- The observational Gamma+I law, after the standard gamma Laplace substitution. -/
noncomputable def gammaClassLaw (w x y z t : ℝ) : Fin 5 → ℝ :=
  ![1-w*mass (spectralProb jcMatrix (jcDistances x y z) t),
    w*spectralProb jcMatrix (jcDistances x y z) t 0,
    w*spectralProb jcMatrix (jcDistances x y z) t 1,
    w*spectralProb jcMatrix (jcDistances x y z) t 2,
    w*spectralProb jcMatrix (jcDistances x y z) t 3]

noncomputable def labelledLaw (p : Fin 5 → ℝ) (a b c : Fin 4) : ℝ :=
  p (equalityClass a b c)/classMultiplicity (equalityClass a b c)

end InvariantInfo

open Filter InvariantInfo
open scoped BigOperators Topology
namespace InvariantInfoChallenge

/-- Theorem 2.1. -/
theorem wedge_identity {ι : Type*} [Fintype ι]  (q d : ι → ℝ) (hq : ∀ i, q i ≠ 0) :
    wedge q d = mass q * slopeEnergy q d - (slopeSum d)^2 := by
  sorry

/-- Theorem 2.1. -/
theorem wedge_nonneg {ι : Type*} [Fintype ι]  (q d : ι → ℝ) (hq : ∀ i, 0 < q i) : 0 ≤ wedge q d := by
  sorry

/-- Theorem 2.1. -/
theorem fisherWW_formula {ι : Type*} [Fintype ι]  (w : ℝ) (q : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWW w q = mass q / (w * (1 - w * mass q)) := by
  sorry

/-- Theorem 2.1. -/
theorem fisherWA_formula {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWA w q d = slopeSum d / (1 - w * mass q) := by
  sorry

/-- Theorem 2.1. -/
theorem fisherAA_formula {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) :
    fisherAA w q d = w * slopeEnergy q d +
      w^2 * (slopeSum d)^2 / (1 - w * mass q) := by
  sorry

/-- Theorem 2.1. -/
theorem fisherAA_wedge {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherAA w q d =
      w * (slopeEnergy q d - w * wedge q d) / (1 - w * mass q) := by
  sorry

/-- Theorem 2.1. -/
theorem efficientInfo_formula {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0)
    (hden : slopeEnergy q d - w * wedge q d ≠ 0) :
    efficientInfo w q d = closedInfo w q d := by
  sorry

/-- Theorem 2.1. -/
theorem fisher_determinant {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ) (hw : w ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hz : 1 - w * mass q ≠ 0) :
    fisherWW w q * fisherAA w q d - (fisherWA w q d)^2 =
      wedge q d / (1 - w * mass q) := by
  sorry

/-- Theorem 2.1. -/
theorem profiled_denominator_pos {ι : Type*} [Fintype ι]  (w : ℝ) (q d : ι → ℝ)
    (hw : 0 < w) (hq : ∀ i, 0 < q i) (hz : 0 < 1-w*mass q)
    (hA : 0 < slopeEnergy q d) :
    0 < slopeEnergy q d - w * wedge q d := by
  sorry

/-- Lemma 2.2. -/
theorem rawTripod_class_formula (u v z : ℝ) (a b c : Fin 4) :
    rawTripod u v z a b c =
      jcClassPolynomial u v z (equalityClass a b c)/
        classMultiplicity (equalityClass a b c) := by
  sorry

/-- Lemma 2.2. -/
theorem jc_laplace_polynomial (u v z : ℝ) :
    jcClassPolynomial u v z = jcLaplaceLaw ![u*v,u*z,v*z,u*v*z] := by
  sorry

/-- Lemma 2.2. -/
theorem gamma_class_law_formula (w x y z t : ℝ) (i : Fin 5) :
    gammaClassLaw w x y z t i =
      (if i = 0 then 1-w else 0)+
      w*jcLaplaceLaw (fun j => 1-gammaDeficit (jcDistances x y z j) t) i := by
  sorry

/-- Lemma 2.2. -/
theorem gamma_class_law_mass (w x y z t : ℝ) :
    (∑ i, gammaClassLaw w x y z t i) = 1 := by
  sorry

/-- Lemma 2.2. -/
theorem labelled_likelihood_factorization (n : ℕ) (a b c : Fin n → Fin 4)
    (p : Fin 5 → ℝ) :
    (∏ i, labelledLaw p (a i) (b i) (c i)) =
      (∏ i, (classMultiplicity (equalityClass (a i) (b i) (c i)))⁻¹) *
      ∏ i, p (equalityClass (a i) (b i) (c i)) := by
  sorry

/-- Lemma 2.2. -/
theorem labelled_information_reduction (p u v : Fin 5 → ℝ)
    (hp : ∀ i, p i ≠ 0) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      labelledLaw u a b c * labelledLaw v a b c / labelledLaw p a b c) =
      ∑ i : Fin 5, u i*v i/p i := by
  sorry

/-- Lemma 3.1. -/
theorem deficit_hasDerivAt (s alpha : ℝ) (hs : 0 < s) (ha : 0 < alpha) :
    HasDerivAt (deficit s)
      (Real.exp (-alpha*Real.log (1+s/alpha)) *
        (Real.log (1+s/alpha)-s/(s+alpha))) alpha := by
  sorry

/-- Lemma 3.1. -/
theorem slope_hasDerivAt (s t : ℝ) (hs : 0 < s) :
    HasDerivAt (deficit s) (slope s t) (shape t) := by
  sorry

/-- Lemma 3.1. -/
theorem gamma_probability_remainder (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t*(gammaDeficit s t/shape t-t-Real.log s)) atTop (𝓝 0) := by
  sorry

/-- Lemma 3.1. -/
theorem gamma_derivative_remainder (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => t*(slope s t-t-Real.log s+1)) atTop (𝓝 0) := by
  sorry

/-- Lemma 3.2. -/
theorem cross_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (i j : ι) :
    Tendsto (fun t => (q t i*d t j-q t j*d t i)/shape t)
      atTop (𝓝 (a i*b j-a j*b i)) := by
  sorry

/-- Lemma 3.2. -/
theorem scaled_wedge_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => t^2*wedge (q t) (d t)) atTop (𝓝 (wedge a b)) := by
  sorry

/-- Lemma 3.2. -/
theorem scaled_energy_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => (shape t/t)*slopeEnergy (q t) (d t))
      atTop (𝓝 (∑ i, a i)) := by
  sorry

/-- Lemma 3.2. -/
theorem profiled_denominator_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (w : ℝ) (ha : ∀ i, a i ≠ 0) :
    Tendsto (fun t => (shape t/t)*
      (slopeEnergy (q t) (d t)-w*wedge (q t) (d t)))
      atTop (𝓝 (∑ i, a i)) := by
  sorry

/-- Lemma 3.2. -/
theorem mass_scaled_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  :
    Tendsto (fun t => mass (q t)/(shape t*t)) atTop (𝓝 (∑ i, a i)) := by
  sorry

/-- Lemma 3.2. -/
theorem mass_zero {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  : Tendsto (fun t => mass (q t)) atTop (𝓝 0) := by
  sorry

/-- Theorem 3.3. -/
theorem efficient_information_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (w : ℝ) (hw : w ≠ 0) (ha : ∀ i, 0 < a i)
    (hK : (∑ i, a i) ≠ 0) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w (q t) (d t))
      atTop (𝓝 (leadingConstant a b/w)) := by
  sorry

/-- Theorem 3.3. -/
theorem known_information_limit {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (w : ℝ) (hw : w ≠ 0) (ha : ∀ i, 0 < a i) :
    Tendsto (fun t => fisherWW w (q t)/(shape t*t))
      atTop (𝓝 ((∑ i, a i)/w)) := by
  sorry

/-- Theorem 3.3. -/
theorem eventually_probability_positive {ι : Type*} [Fintype ι]
    (q d : ℝ → ι → ℝ) (a b : ι → ℝ)
    (hq : ∀ i, Tendsto (fun t => t*(q t i/shape t-a i*t-b i)) atTop (𝓝 0))
    (hd : ∀ i, Tendsto (fun t => t*(d t i-a i*t-b i+a i)) atTop (𝓝 0))  (ha : ∀ i, 0 < a i) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 0 < q t i := by
  sorry

/-- Theorem 3.3. -/
theorem spectral_information_limit {ι κ : Type*} [Fintype ι] [Fintype κ]  (M : ι → κ → ℝ) (s : κ → ℝ)
    (hs : ∀ j, 0 < s j) (ha : ∀ i, 0 < spectralLeading M i)
    (hK : (∑ i, spectralLeading M i) ≠ 0) (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w
      (spectralProb M s t) (spectralSlope M s t))
      atTop (𝓝 (leadingConstant (spectralLeading M) (spectralIntercept M s)/w)) := by
  sorry

/-- Theorem 3.3. -/
theorem spectral_known_limit {ι κ : Type*} [Fintype ι] [Fintype κ]  (M : ι → κ → ℝ) (s : κ → ℝ)
    (hs : ∀ j, 0 < s j) (ha : ∀ i, 0 < spectralLeading M i)
    (w : ℝ) (hw : w ≠ 0) :
    Tendsto (fun t => fisherWW w (spectralProb M s t)/(shape t*t))
      atTop (𝓝 ((∑ i, spectralLeading M i)/w)) := by
  sorry

/-- Theorem 3.3. -/
theorem spectral_hasDerivAt {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ι → κ → ℝ) (s : κ → ℝ) (hs : ∀ j, 0 < s j)  (i : ι) (t : ℝ) :
    HasDerivAt (fun alpha => ∑ j, M i j * deficit (s j) alpha)
      (spectralSlope M s t i) (shape t) := by
  sorry

/-- Lemma 4.1. -/
theorem jc_leading_values : spectralLeading jcMatrix = ![3/16,3/16,3/16,3/8] := by
  sorry

/-- Lemma 4.1. -/
theorem jc_leading_sum : (∑ i, spectralLeading jcMatrix i) = 15/16 := by
  sorry

/-- Lemma 4.1. -/
theorem jc_constant_formula (x y z : ℝ) :
    leadingConstant (spectralLeading jcMatrix)
      (spectralIntercept jcMatrix (jcDistances x y z)) = jcConstant x y z := by
  sorry

/-- Lemma 4.1. -/
theorem gamma_class_law_eventually_positive (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    ∀ᶠ t : ℝ in atTop, ∀ i, 0 < gammaClassLaw w x y z t i := by
  sorry

/-- Theorem 4.2. -/
theorem jc_efficient_information_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => (t^3/shape t)*efficientInfo w
      (spectralProb jcMatrix (jcDistances x y z) t)
      (spectralSlope jcMatrix (jcDistances x y z) t))
      atTop (𝓝 (jcConstant x y z/w)) := by
  sorry

/-- Theorem 4.2. -/
theorem jc_known_information_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => fisherWW w
      (spectralProb jcMatrix (jcDistances x y z) t)/(shape t*t))
      atTop (𝓝 (15/(16*w))) := by
  sorry

/-- Theorem 4.2. -/
theorem jc_relative_efficiency_limit (x y z w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    Tendsto (fun t => t^4 *
      efficientInfo w (spectralProb jcMatrix (jcDistances x y z) t)
        (spectralSlope jcMatrix (jcDistances x y z) t) /
      fisherWW w (spectralProb jcMatrix (jcDistances x y z) t))
      atTop (𝓝 (16*jcConstant x y z/15)) := by
  sorry

/-- Corollary 4.3. -/
theorem jc_constant_positive (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < jcConstant x y z := by
  sorry

/-- Corollary 4.3. -/
theorem jc_constant_lower_bound (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (18/5 : ℝ)*(Real.log (3/2 : ℝ))^2 ≤ jcConstant x y z := by
  sorry

/-- Corollary 4.3. -/
theorem jc_constant_minimizers (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    jcConstant x y z = (18/5 : ℝ)*(Real.log (3/2 : ℝ))^2 ↔ x=y ∧ y=z := by
  sorry

end InvariantInfoChallenge
