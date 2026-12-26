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
