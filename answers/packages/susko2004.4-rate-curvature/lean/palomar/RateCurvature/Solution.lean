import RateCurvature.Main


/-! Proofs by the rate curvature library. -/


namespace RateCurvatureChallenge

noncomputable section


def gammaDistance (β : ℝ) (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  β * (Real.exp (-(Real.log (L t)) / β) - 1)

def gammaSlope (β : ℝ) (L M₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(Real.log (L t)) / β) * M₁ t / L t

def gammaCurvature (β : ℝ) (L M₁ M₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(Real.log (L t)) / β) / (β * (L t) ^ 2) *
    ((β + 1) * (M₁ t) ^ 2 - β * L t * M₂ t)

def slowMass (p a t : ℝ) : ℝ := p * Real.exp (-a * t)
def fastMass (p b t : ℝ) : ℝ := (1 - p) * Real.exp (-b * t)

def twoLaplace (p a b t : ℝ) : ℝ := slowMass p a t + fastMass p b t
def twoMoment₁ (p a b t : ℝ) : ℝ := a * slowMass p a t + b * fastMass p b t
def twoMoment₂ (p a b t : ℝ) : ℝ := a ^ 2 * slowMass p a t + b ^ 2 * fastMass p b t

def curvaturePolynomial (a b β z : ℝ) : ℝ :=
  a ^ 2 + (2 * a * b - β * (b - a) ^ 2) * z + b ^ 2 * z ^ 2

def rootCenter (a b β : ℝ) : ℝ := β * (b - a) ^ 2 - 2 * a * b
def discriminant (a b β : ℝ) : ℝ := (rootCenter a b β) ^ 2 - 4 * a ^ 2 * b ^ 2
def lowerRoot (a b β : ℝ) : ℝ :=
  (rootCenter a b β - Real.sqrt (discriminant a b β)) / (2 * b ^ 2)
def upperRoot (a b β : ℝ) : ℝ :=
  (rootCenter a b β + Real.sqrt (discriminant a b β)) / (2 * b ^ 2)

def odds (z₀ δ t : ℝ) : ℝ := z₀ * Real.exp (-δ * t)
def crossingTime (z₀ δ z : ℝ) : ℝ := Real.log (z₀ / z) / δ
def tailTime (a δ D : ℝ) : ℝ := max 0 (Real.log (D / a ^ 2) / δ)

def weightedMean {ι : Type*} [Fintype ι] (w r : ι → ℝ) : ℝ := ∑ i, w i * r i
def weightedSecond {ι : Type*} [Fintype ι] (w r : ι → ℝ) : ℝ := ∑ i, w i * r i ^ 2

def finiteMoment {ι : Type*} [Fintype ι] (w r : ι → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i, (w i * Real.exp (-r i * t)) * r i ^ k

def tiltedWeight {ι : Type*} [Fintype ι] (w r : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (w i * Real.exp (-r i * t)) / finiteMoment w r 0 t

def latticeRate {ι : Type*} (a δ : ℝ) (k : ι → ℕ) (i : ι) : ℝ :=
  a + δ * (k i : ℝ)

def latticeCoordinate (δ t : ℝ) : ℝ := Real.exp (-δ * t)
def latticeTime (δ x : ℝ) : ℝ := -Real.log x / δ

def latticeMomentPolynomial {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a δ : ℝ) (k : ι → ℕ) (j : ℕ) : Polynomial ℝ :=
  ∑ i, Polynomial.monomial (k i) (w i * latticeRate a δ k i ^ j)

def latticeCurvaturePolynomial {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a δ β : ℝ) (k : ι → ℕ) : Polynomial ℝ :=
  Polynomial.C (β + 1) * latticeMomentPolynomial w a δ k 1 ^ 2 -
    Polynomial.C β * latticeMomentPolynomial w a δ k 0 *
      latticeMomentPolynomial w a δ k 2


variable {ι : Type*} [Fintype ι]


/-- Theorem 6, distinct zero bound for finite support. -/
theorem support_curvature_zero_count {β : ℝ} (hβ : 0 < β)
    (w r : ι → ℝ) (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 ≤ r i)
    (hi : Function.Injective r) (j : ι) (hj : 0 < r j) (T : Finset ℝ)
    (hT : ∀ x ∈ T, deriv (deriv (gammaDistance β (finiteMoment w r 0))) x = 0) :
    T.card + 2 ≤ Fintype.card ι + (Finset.univ.filter fun i => 0 < r i).card := by
  exact RateCurvature.support_curvature_zero_count hβ w r hw hr hi j hj T hT

/-- Theorem 1: actual second derivative. -/
theorem two_rate_curvature {p β : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hβ : 0 < β) (a b t : ℝ) :
    deriv (deriv (gammaDistance β (twoLaplace p a b))) t =
      Real.exp (-(Real.log (twoLaplace p a b t)) / β) /
          (β * (twoLaplace p a b t) ^ 2) *
        (slowMass p a t ^ 2 * curvaturePolynomial a b β
          (fastMass p b t / slowMass p a t)) := by
  exact RateCurvature.two_rate_curvature hp hp' hβ a b t

/-- Theorem 1: exponential odds. -/
theorem mass_ratio_eq_odds {p : ℝ} (hp : p ≠ 0) (a b t : ℝ) :
    fastMass p b t / slowMass p a t = odds ((1 - p) / p) (b - a) t := by
  exact RateCurvature.mass_ratio_eq_odds hp a b t

/-- Theorem 1: nonnegative threshold regime. -/
theorem curvature_nonneg_of_threshold {a b β z : ℝ}
    (h : β * (b - a) ^ 2 ≤ 4 * a * b) (hz : 0 ≤ z) :
    0 ≤ curvaturePolynomial a b β z := by
  exact RateCurvature.curvature_nonneg_of_threshold h hz

/-- Theorem 1: strict threshold regime. -/
theorem curvature_positive_of_strict_threshold {a b β z : ℝ}
    (h : β * (b - a) ^ 2 < 4 * a * b) (hz : 0 < z) :
    0 < curvaturePolynomial a b β z := by
  exact RateCurvature.curvature_positive_of_strict_threshold h hz

/-- Theorem 1: threshold equality. -/
theorem curvature_zero_at_threshold {a b β z : ℝ}
    (h : β * (b - a) ^ 2 = 4 * a * b) :
    curvaturePolynomial a b β z = 0 ↔ b * z = a := by
  exact RateCurvature.curvature_zero_at_threshold h

/-- Theorem 1: positive discriminant. -/
theorem discriminant_pos_of_threshold {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) : 0 < discriminant a b β := by
  exact RateCurvature.discriminant_pos_of_threshold ha hb h

/-- Theorem 1: positive ordered roots. -/
theorem roots_ordered {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) :
    0 < lowerRoot a b β ∧ lowerRoot a b β < upperRoot a b β := by
  exact RateCurvature.roots_ordered ha hb h

/-- Theorem 1: negative sign. -/
theorem curvature_negative_iff_between {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) (z : ℝ) :
    curvaturePolynomial a b β z < 0 ↔
      lowerRoot a b β < z ∧ z < upperRoot a b β := by
  exact RateCurvature.curvature_negative_iff_between ha hb h z

/-- Theorem 1: all zeros. -/
theorem curvature_zero_iff_roots {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) (z : ℝ) :
    curvaturePolynomial a b β z = 0 ↔ z = lowerRoot a b β ∨ z = upperRoot a b β := by
  exact RateCurvature.curvature_zero_iff_roots ha hb h z

/-- Theorem 1: positive sign. -/
theorem curvature_positive_iff_outside {a b β : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 4 * a * b < β * (b - a) ^ 2) (z : ℝ) :
    0 < curvaturePolynomial a b β z ↔ z < lowerRoot a b β ∨ upperRoot a b β < z := by
  exact RateCurvature.curvature_positive_iff_outside ha hb h z

/-- Theorem 1: invariant-atom identity. -/
theorem zero_rate_curvature (b β z : ℝ) :
    curvaturePolynomial 0 b β z = b ^ 2 * z * (z - β) := by
  exact RateCurvature.zero_rate_curvature b β z

/-- Theorem 1: invariant-atom negative sign. -/
theorem zero_rate_negative_iff {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (β : ℝ) :
    curvaturePolynomial 0 b β z < 0 ↔ z < β := by
  exact RateCurvature.zero_rate_negative_iff hb hz β

/-- Theorem 1: invariant-atom zero. -/
theorem zero_rate_zero_iff {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (β : ℝ) :
    curvaturePolynomial 0 b β z = 0 ↔ z = β := by
  exact RateCurvature.zero_rate_zero_iff hb hz β

/-- Theorem 1: invariant-atom positive sign. -/
theorem zero_rate_positive_iff {b z : ℝ} (hb : 0 < b) (hz : 0 < z) (β : ℝ) :
    0 < curvaturePolynomial 0 b β z ↔ β < z := by
  exact RateCurvature.zero_rate_positive_iff hb hz β

/-- Theorem 1: monotone traversal. -/
theorem odds_strictAnti {z₀ δ : ℝ} (hz : 0 < z₀) (hδ : 0 < δ) :
    StrictAnti (odds z₀ δ) := by
  exact RateCurvature.odds_strictAnti hz hδ

/-- Theorem 1: exact crossing. -/
theorem odds_at_crossing {z₀ δ z : ℝ} (h₀ : 0 < z₀) (hδ : δ ≠ 0) (hz : 0 < z) :
    odds z₀ δ (crossingTime z₀ δ z) = z := by
  exact RateCurvature.odds_at_crossing h₀ hδ hz

/-- Theorem 1: unique crossing. -/
theorem odds_crossing_iff {z₀ δ z : ℝ} (h₀ : 0 < z₀) (hδ : 0 < δ)
    (hz : 0 < z) (t : ℝ) :
    odds z₀ δ t = z ↔ t = crossingTime z₀ δ z := by
  exact RateCurvature.odds_crossing_iff h₀ hδ hz t

/-- Theorem 1: positive crossing time. -/
theorem crossing_positive {z₀ δ z : ℝ} (hδ : 0 < δ) (hz : 0 < z) (hzz : z < z₀) :
    0 < crossingTime z₀ δ z := by
  exact RateCurvature.crossing_positive hδ hz hzz

/-- Theorem 2: normalization and signs. -/
theorem rational_witness :
    (10 / 19 : ℝ) * (1 / 10) + (1 - 10 / 19) * 2 = 1 ∧
    0 < curvaturePolynomial (1 / 10) 2 1 (9 / 10) ∧
    curvaturePolynomial (1 / 10) 2 1 (1 / 10) < 0 ∧
    0 < curvaturePolynomial (1 / 10) 2 1 (1 / 1000) := by
  exact RateCurvature.rational_witness

/-- Theorem 2: exact polynomial and values. -/
theorem rational_witness_values :
    (∀ z : ℝ, curvaturePolynomial (1 / 10) 2 1 z = (1 - 321 * z + 400 * z ^ 2) / 100) ∧
    curvaturePolynomial (1 / 10) 2 1 (9 / 10) = 361 / 1000 ∧
    curvaturePolynomial (1 / 10) 2 1 (1 / 10) = -271 / 1000 ∧
    curvaturePolynomial (1 / 10) 2 1 (1 / 1000) = 3397 / 500000 := by
  exact RateCurvature.rational_witness_values

/-- Lemma 3: finite weighted variance. -/
theorem finite_variance_bound (w r : ι → ℝ) (j : ι) {a b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hj : r j = a) :
    a ≤ weightedMean w r ∧
      weightedSecond w r - (weightedMean w r) ^ 2 ≤ (b - a) ^ 2 * (1 - w j) := by
  exact RateCurvature.finite_variance_bound w r j hw hsum hr hj

/-- Theorem 4: concrete tilted tail. -/
theorem finite_tilted_tail_bound {a δ t : ℝ} (w r : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hj : r j = a) (hgap : ∀ i, i ≠ j → a + δ ≤ r i) (ht : 0 ≤ t) :
    1 - tiltedWeight w r t j ≤ ((1 - w j) / w j) * Real.exp (-δ * t) := by
  exact RateCurvature.finite_tilted_tail_bound w r j hw hsum hj hgap ht

/-- Theorem 4: finite-distance certificate. -/
theorem finite_exponential_tail_certificate {a b β δ t : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (w r : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hj : r j = a)
    (hgap : ∀ i, i ≠ j → a + δ ≤ r i) (ht : 0 ≤ t)
    (hsmall : β * (b - a) ^ 2 * (((1 - w j) / w j) * Real.exp (-δ * t)) < a ^ 2) :
    0 < deriv (deriv (gammaDistance β (finiteMoment w r 0))) t := by
  exact RateCurvature.finite_exponential_tail_certificate ha hβ w r j hw hsum hr hj hgap ht hsmall

/-- Theorem 4: explicit eventual convexity. -/
theorem finite_eventual_convexity {a b β δ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (w r : ι → ℝ) (j : ι)
    (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hj : r j = a)
    (hgap : ∀ i, i ≠ j → a + δ ≤ r i) (t : ℝ)
    (ht : tailTime a δ (β * (b - a) ^ 2 * ((1 - w j) / w j)) < t) :
    0 < deriv (deriv (gammaDistance β (finiteMoment w r 0))) t := by
  exact RateCurvature.finite_eventual_convexity ha hβ hδ w r j hw hsum hr hj hgap t ht

/-- Theorem 5: actual finite-moment polynomial bridge. -/
theorem lattice_finiteMoment (w : ι → ℝ) (a δ : ℝ)
    (k : ι → ℕ) (j : ℕ) (t : ℝ) :
    finiteMoment w (latticeRate a δ k) j t =
      Real.exp (-a * t) * (latticeMomentPolynomial w a δ k j).eval
        (latticeCoordinate δ t) := by
  exact RateCurvature.lattice_finiteMoment w a δ k j t

/-- Theorem 5: polynomial numerator identity. -/
theorem lattice_curvature_numerator (w : ι → ℝ) (a δ β : ℝ)
    (k : ι → ℕ) (t : ℝ) :
    (β + 1) * finiteMoment w (latticeRate a δ k) 1 t ^ 2 -
        β * finiteMoment w (latticeRate a δ k) 0 t *
          finiteMoment w (latticeRate a δ k) 2 t =
      Real.exp (-a * t) ^ 2 *
        (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) := by
  exact RateCurvature.lattice_curvature_numerator w a δ β k t

/-- Theorem 5: actual second derivative. -/
theorem lattice_curvature {β : ℝ} (hβ : 0 < β) (w : ι → ℝ)
    (a δ : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i) (t : ℝ) :
    deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t =
      (Real.exp (-(Real.log (finiteMoment w (latticeRate a δ k) 0 t)) / β) /
        (β * finiteMoment w (latticeRate a δ k) 0 t ^ 2) *
        Real.exp (-a * t) ^ 2) *
          (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) := by
  exact RateCurvature.lattice_curvature hβ w a δ k j hw t

/-- Theorem 5: all three signs. -/
theorem lattice_curvature_signs {β : ℝ} (hβ : 0 < β) (w : ι → ℝ)
    (a δ : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i) (t : ℝ) :
    (deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t < 0 ↔
      (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) < 0) ∧
    (deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0 ↔
      (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t) = 0) ∧
    (0 < deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t ↔
      0 < (latticeCurvaturePolynomial w a δ β k).eval (latticeCoordinate δ t)) := by
  exact RateCurvature.lattice_curvature_signs hβ w a δ k j hw t

/-- Theorem 5: zero-polynomial branch. -/
theorem lattice_zero_polynomial {β : ℝ} (hβ : 0 < β) (w : ι → ℝ)
    (a δ : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i)
    (hzero : latticeCurvaturePolynomial w a δ β k = 0) (t : ℝ) :
    deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0 := by
  exact RateCurvature.lattice_zero_polynomial hβ w a δ k j hw hzero t

/-- Theorem 5: coordinate injectivity. -/
theorem latticeCoordinate_injective {δ : ℝ} (hδ : δ ≠ 0) :
    Function.Injective (latticeCoordinate δ) := by
  exact RateCurvature.latticeCoordinate_injective hδ

/-- Theorem 5: root-to-time inverse. -/
theorem lattice_coordinate_at_time {δ x : ℝ} (hδ : δ ≠ 0) (hx : 0 < x) :
    latticeCoordinate δ (latticeTime δ x) = x := by
  exact RateCurvature.lattice_coordinate_at_time hδ hx

/-- Theorem 5: time-to-root inverse. -/
theorem lattice_time_at_coordinate {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    latticeTime δ (latticeCoordinate δ t) = t := by
  exact RateCurvature.lattice_time_at_coordinate hδ t

/-- Theorem 5: positive-time domain. -/
theorem lattice_positive_time_domain {δ t : ℝ} (hδ : 0 < δ) :
    0 < latticeCoordinate δ t ∧ (latticeCoordinate δ t < 1 ↔ 0 < t) := by
  exact RateCurvature.lattice_positive_time_domain hδ

/-- Theorem 5: exact root-time correspondence. -/
theorem lattice_root_time_iff {β δ x : ℝ} (hβ : 0 < β) (hδ : δ ≠ 0)
    (hx : 0 < x) (w : ι → ℝ) (a : ℝ) (k : ι → ℕ)
    (j : ι) (hw : ∀ i, 0 < w i) :
    deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0)))
      (latticeTime δ x) = 0 ↔ (latticeCurvaturePolynomial w a δ β k).eval x = 0 := by
  exact RateCurvature.lattice_root_time_iff hβ hδ hx w a k j hw

/-- Theorem 5: finite curvature zero set. -/
theorem lattice_curvature_zero_set_finite {β δ : ℝ} (hβ : 0 < β) (hδ : δ ≠ 0)
    (w : ι → ℝ) (a : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i)
    (hB : latticeCurvaturePolynomial w a δ β k ≠ 0) :
    Set.Finite {t : ℝ |
      deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0} := by
  exact RateCurvature.lattice_curvature_zero_set_finite hβ hδ w a k j hw hB

/-- Theorem 5: moment polynomial degree. -/
theorem latticeMomentPolynomial_degree (w : ι → ℝ) (a δ : ℝ) (k : ι → ℕ)
    (j M : ℕ) (hk : ∀ i, k i ≤ M) :
    (latticeMomentPolynomial w a δ k j).natDegree ≤ M := by
  exact RateCurvature.latticeMomentPolynomial_degree w a δ k j M hk

/-- Theorem 5: curvature polynomial degree. -/
theorem latticeCurvaturePolynomial_degree (w : ι → ℝ) (a δ β : ℝ) (k : ι → ℕ)
    (M : ℕ) (hk : ∀ i, k i ≤ M) :
    (latticeCurvaturePolynomial w a δ β k).natDegree ≤ 2 * M := by
  exact RateCurvature.latticeCurvaturePolynomial_degree w a δ β k M hk

/-- Theorem 5: distinct curvature zero count. -/
theorem lattice_curvature_zero_count {β δ : ℝ} (hβ : 0 < β) (hδ : δ ≠ 0)
    (w : ι → ℝ) (a : ℝ) (k : ι → ℕ) (j : ι) (hw : ∀ i, 0 < w i)
    (hB : latticeCurvaturePolynomial w a δ β k ≠ 0) (T : Finset ℝ)
    (hT : ∀ t ∈ T,
      deriv (deriv (gammaDistance β (finiteMoment w (latticeRate a δ k) 0))) t = 0) :
    T.card ≤ (latticeCurvaturePolynomial w a δ β k).natDegree := by
  exact RateCurvature.lattice_curvature_zero_count hβ hδ w a k j hw hB T hT


end
end RateCurvatureChallenge
