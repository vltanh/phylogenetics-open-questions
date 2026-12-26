import Mathlib

/-! Independent statements for proof comparison. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace KernelCalibration

open scoped BigOperators

abbrev Base := Fin 4
abbrev Word (n : ℕ) := Fin n → Base

def baseSign (a b : Base) : ℝ :=
  if a = 0 then 1
  else if a = 1 then (if b = 0 ∨ b = 2 then 1 else -1)
  else if a = 2 then (if b = 0 ∨ b = 1 then 1 else -1)
  else (if b = 0 ∨ b = 3 then 1 else -1)

def zeroWord (n : ℕ) : Word n := fun _ => 0

def character {n : ℕ} (a x : Word n) : ℝ := ∏ i, baseSign (a i) (x i)

def degree {n : ℕ} (a : Word n) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ 0).card

def mass (n : ℕ) : ℝ := 4 ^ n

def average {n : ℕ} (f : Word n → ℝ) : ℝ := (∑ x, f x) / mass n

def coefficient {n : ℕ} (f : Word n → ℝ) (a : Word n) : ℝ :=
  average (fun x => f x * character a x)

def transition (ρ : ℝ) (a b : Base) : ℝ :=
  if a = b then (1 + 3 * ρ) / 4 else (1 - ρ) / 4

def wordTransition {n : ℕ} (ρ : ℝ) (x y : Word n) : ℝ :=
  ∏ i, transition ρ (x i) (y i)

def noise {n : ℕ} (ρ : ℝ) (f : Word n → ℝ) (x : Word n) : ℝ :=
  ∑ y, wordTransition ρ x y * f y

def scalarMoment {n : ℕ} (ρ : ℝ) (f : Word n → ℝ) : ℝ :=
  average (fun x => ∑ y, wordTransition ρ x y * (f x - f y) ^ 2)

def energy {n d : ℕ} (f : Word n → Fin d → ℝ) (a : Word n) : ℝ :=
  ∑ z, (coefficient (fun x => f x z) a) ^ 2

def expectedDistance {n d : ℕ} (ρ : ℝ) (f : Word n → Fin d → ℝ) : ℝ :=
  average (fun x => ∑ y, wordTransition ρ x y * ∑ z, (f x z - f y z) ^ 2)

def window {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1)) (x : Word L) : Word k :=
  fun j => x ⟨i.val + j.val, by omega⟩

def embed {L k : ℕ} (h : k ≤ L) (i : Fin (L - k + 1)) (a : Word k) : Word L :=
  fun j => if hj : i.val ≤ j.val ∧ j.val < i.val + k
    then a ⟨j.val - i.val, by omega⟩ else 0

def profile {L k d : ℕ} (h : k ≤ L) (φ : Word k → Fin d → ℝ)
    (x : Word L) (z : Fin d) : ℝ := ∑ i : Fin (L - k + 1), φ (window h i x) z

def pooled {L k : ℕ} (h : k ≤ L) (θ : Word k → ℝ) (b : Word L) : ℝ :=
  ∑ i : Fin (L - k + 1), ∑ a : Word k, if embed h i a = b then θ a else 0

def spectralWeight {n d : ℕ} (f : Word n → Fin d → ℝ) (r : ℕ) : ℝ :=
  ∑ a : Word n, if degree a = r then energy f a else 0

def curve {k : ℕ} (A : Fin (k + 1) → ℝ) (ρ : ℝ) : ℝ :=
  2 * ∑ r : Fin (k + 1), A r * (1 - ρ ^ r.val)

def intervalPool (N m : ℕ) (c : Fin m → ℝ) (p : ℕ) : ℝ :=
  ∑ j : Fin m, if j.val ≤ p ∧ p < j.val + N then c j else 0

def overlap (N : ℕ) (i j : ℕ) : ℕ := N - (max i j - min i j)

def overlapForm (N m : ℕ) (c : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (overlap N i.val j.val : ℝ) * c i * c j

def baseXor (a b : Base) : Base :=
  ⟨Nat.xor a.val b.val, by fin_cases a <;> fin_cases b <;> decide⟩

def wordXor {n : ℕ} (a b : Word n) : Word n := fun i => baseXor (a i) (b i)

def hamming {n : ℕ} (a b : Word n) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ b i).card

def convolutionFeature {k : ℕ} (g : Word k → ℝ) (w z : Word k) : ℝ :=
  g (wordXor w z)

def convolutionProfile {L k : ℕ} (h : k ≤ L) (g : Word k → ℝ)
    (x : Word L) (z : Word k) : ℝ :=
  ∑ i : Fin (L - k + 1), convolutionFeature g (window h i x) z

def convolutionDistance {L k : ℕ} (h : k ≤ L) (g : Word k → ℝ)
    (x y : Word L) : ℝ :=
  ∑ z : Word k, (convolutionProfile h g x z - convolutionProfile h g y z) ^ 2

def convolutionMoment {L k : ℕ} (h : k ≤ L) (g : Word k → ℝ) (ρ : ℝ) : ℝ :=
  average (fun x => ∑ y, wordTransition ρ x y * convolutionDistance h g x y)

def ball {k : ℕ} (r : ℕ) (w : Word k) : ℝ := if degree w ≤ r then 1 else 0

def ballEigenvalue {k : ℕ} (r : ℕ) (a : Word k) : ℝ :=
  ∑ w : Word k, ball r w * character a w

def mismatchWeight (k r N j : ℕ) : ℝ :=
  (N : ℝ) / mass k * ∑ a : Word k,
    if degree a = j then (ballEigenvalue r a) ^ 2 else 0

def krawtchoukBall (k r j : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (r + 1), ∑ s ∈ Finset.range (d + 1),
    (-1 : ℝ) ^ s * 3 ^ (d - s) * (j.choose s : ℝ) * ((k - j).choose (d - s) : ℝ)

def refineBracket {k : ℕ} (A : Fin (k+1) → ℝ) (D : ℝ) (b : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (b.1 + b.2) / 2
  if D ≤ curve A mid then (mid, b.2) else (b.1, mid)

def bisect {k : ℕ} (A : Fin (k+1) → ℝ) (D : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n+1 => refineBracket A D (bisect A D n)

/-- The two different nontrivial DNA characters mark the start and end of a lag. -/
def lagWord (L i a : ℕ) : Word L := fun z =>
  if z.val = i then 1 else if z.val = i + a + 1 then 2 else 0

abbrev Triple (L k : ℕ) := Fin (k-1) × Fin (L-k+1) × Fin (L-k+1)

def joint {L : ℕ} (ρ : ℝ) (G : Word L → Word L → ℝ) : ℝ :=
  average (fun x => ∑ y, wordTransition ρ x y * G x y)

def lagTerm {L k : ℕ} (u : Triple L k) (x y : Word L) : ℝ :=
  character (lagWord L u.2.1.val u.1.val) x * character (lagWord L u.2.2.val u.1.val) y

def lagTotal (k : ℕ) {L : ℕ} (x y : Word L) : ℝ :=
  ∑ u : Triple L k, lagTerm u x y

def lagScore (k : ℕ) {L : ℕ} (x y : Word L) : ℝ :=
  lagTotal k x y / (((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ))

def lagProjection {L k : ℕ} (h : k ≤ L) (r : ℕ) (x : Word L) (a : Fin (k-1)) : ℝ :=
  (∑ z : Word k, convolutionProfile h (ball r) x z * character (lagWord k 0 a.val) z) /
    krawtchoukBall k r 2

def projectedScore {L k : ℕ} (h : k ≤ L) (r : ℕ) (x y : Word L) : ℝ :=
  (∑ a, lagProjection h r x a * lagProjection h r y a) /
    (((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ))

def lagMean {L k : ℕ} (ρ : ℝ) (u : Triple L k) : ℝ :=
  if u.2.1 = u.2.2 then ρ^2 else 0

def collision (i j : ℕ) : ℝ := if i = j then 1 else 0

def lagBudget {L k : ℕ} (v u : Triple L k) : ℝ :=
  (if v = u then 1 else 0) + (if v = (u.1,u.2.2,u.2.1) then 1 else 0) +
  if u.2.1 = u.2.2 ∧ v.2.1 = v.2.2 then
    collision u.2.1.val v.2.1.val +
    collision (u.2.1.val + u.1.val + 1) v.2.1.val +
    collision u.2.1.val (v.2.1.val + v.1.val + 1) +
    collision (u.2.1.val + u.1.val + 1) (v.2.1.val + v.1.val + 1)
  else 0

def clippedRoot (z : ℝ) : ℝ := Real.sqrt (max 0 (min 1 z))

def lagRisk {L k : ℕ} (h : k ≤ L) (r : ℕ) (ρ ε : ℝ) : ℝ :=
  joint ρ (fun x y => if ε ≤ |clippedRoot (projectedScore h r x y) - ρ| then 1 else 0)

end KernelCalibration
-- END SHARED DEFINITIONS

namespace KernelCalibrationChallenge

open KernelCalibration
open scoped BigOperators

/-- Lemma 3.1, character orthogonality. -/
theorem character_orthogonal {n : ℕ} (a b : Word n) :
    (∑ x : Word n, character a x * character b x) = if a = b then mass n else 0 := by
  sorry

/-- Lemma 3.1, Fourier inversion. -/
theorem fourier_inversion {n : ℕ} (f : Word n → ℝ) (x : Word n) :
    (∑ a : Word n, coefficient f a * character a x) = f x := by
  sorry

/-- Lemma 3.1, literal substitution eigenfunction. -/
theorem noise_character {n : ℕ} (ρ : ℝ) (a x : Word n) :
    noise ρ (character a) x = ρ ^ degree a * character a x := by
  sorry

/-- Lemma 3.1, vector distance moment. -/
theorem expected_distance_formula {n d : ℕ} (ρ : ℝ) (f : Word n → Fin d → ℝ) :
    expectedDistance ρ f =
      2 * ∑ a : Word n, energy f a * (1 - ρ ^ degree a) := by
  sorry

/-- Theorem 3.2, exact overlapping-window coefficients. -/
theorem profile_coefficient {L k d : ℕ} (h : k ≤ L) (φ : Word k → Fin d → ℝ)
    (z : Fin d) (b : Word L) :
    coefficient (fun x => profile h φ x z) b =
      pooled h (coefficient (fun w => φ w z)) b := by
  sorry

/-- Theorem 3.2, degree bound. -/
theorem profile_no_high_degree {L k d : ℕ} (h : k ≤ L)
    (φ : Word k → Fin d → ℝ) (z : Fin d) (b : Word L) (hb : k < degree b) :
    coefficient (fun x => profile h φ x z) b = 0 := by
  sorry

/-- Theorem 3.2, exact finite-window moment. -/
theorem profile_moment_formula {L k d : ℕ} (h : k ≤ L)
    (φ : Word k → Fin d → ℝ) (ρ : ℝ) :
    expectedDistance ρ (profile h φ) =
      2 * ∑ b : Word L,
        (∑ z : Fin d, (pooled h (coefficient (fun w => φ w z)) b)^2) *
          (1 - ρ ^ degree b) := by
  sorry

/-- Theorem 3.2, zero-signal characterization. -/
theorem vector_constant_iff_energy {n d : ℕ} (f : Word n → Fin d → ℝ) :
    (∃ c : Fin d → ℝ, ∀ x z, f x z = c z) ↔
      (∀ a : Word n, a ≠ zeroWord n → energy f a = 0) := by
  sorry

/-- Theorem 3.2, strict calibration for a nonconstant profile. -/
theorem feature_moment_strict {n d : ℕ} (f : Word n → Fin d → ℝ)
    (hf : ¬ ∃ c : Fin d → ℝ, ∀ x z, f x z = c z)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) :
    expectedDistance σ f < expectedDistance ρ f := by
  sorry

/-- Theorem 3.2, constant profile has zero distance. -/
theorem constant_feature_zero {n d : ℕ} (f : Word n → Fin d → ℝ)
    (hf : ∃ c : Fin d → ℝ, ∀ x z, f x z = c z) (ρ : ℝ) :
    expectedDistance ρ f = 0 := by
  sorry

/-- Proposition 3.3, exact interval intersection. -/
theorem interval_overlap_count (N i j : ℕ) :
    ((Finset.Ico i (i+N)) ∩ (Finset.Ico j (j+N))).card = overlap N i j := by
  sorry

/-- Proposition 3.3, Gram identity. -/
theorem overlap_as_squares (N m : ℕ) (c : Fin m → ℝ) :
    overlapForm N m c =
      ∑ p ∈ Finset.range (N+m), (intervalPool N m c p)^2 := by
  sorry

/-- Proposition 3.3, positive definiteness. -/
theorem overlap_positive_definite (N m : ℕ) (hN : 0 < N) (c : Fin m → ℝ)
    (hc : ∃ j, c j ≠ 0) : 0 < overlapForm N m c := by
  sorry

/-- Theorem 4.1, nonzero shifted patterns are distinct. -/
theorem shifted_patterns_distinct {L k : ℕ} (h : k ≤ L) (a : Word k)
    (ha : a ≠ zeroWord k) :
    Function.Injective (fun i : Fin (L - k + 1) => embed h i a) := by
  sorry

/-- Theorem 4.1, cross-window cancellation. -/
theorem shifted_character_moment {L k : ℕ} (h : k ≤ L) (a : Word k) (ρ : ℝ) :
    scalarMoment ρ (fun x : Word L => ∑ i : Fin (L - k + 1),
      character a (window h i x)) =
        2 * (L - k + 1 : ℕ) * (1 - ρ ^ degree a) := by
  sorry

/-- Theorem 4.1, convolution calibration. -/
theorem convolution_moment_formula {L k : ℕ} (h : k ≤ L)
    (g : Word k → ℝ) (ρ : ℝ) :
    convolutionMoment h g ρ = 2 * (L - k + 1 : ℕ) * mass k *
      ∑ a : Word k, (coefficient g a)^2 * (1 - ρ ^ degree a) := by
  sorry

/-- Section 5, literal Hamming-ball feature. -/
theorem ball_feature_is_mismatch {k : ℕ} (r : ℕ) (w z : Word k) :
    convolutionFeature (ball r) w z = if hamming w z ≤ r then 1 else 0 := by
  sorry

/-- Lemma 5.1, exact ball eigenvalues. -/
theorem ball_eigenvalue_krawtchouk {k : ℕ} (r : ℕ) (a : Word k) :
    ballEigenvalue r a = krawtchoukBall k r (degree a) := by
  sorry

/-- Lemma 5.1, character multiplicities. -/
theorem word_weight_multiplicity (k j : ℕ) :
    (∑ a : Word k, if degree a = j then (1 : ℝ) else 0) =
      (k.choose j : ℝ) * 3^j := by
  sorry

/-- Lemma 5.1, weight-one telescoping identity. -/
theorem krawtchouk_weight_one (k r : ℕ) :
    krawtchoukBall k r 1 = 3^r * ((k-1).choose r : ℝ) := by
  sorry

/-- Theorem 5.2, closed spectral weights. -/
theorem mismatch_weight_closed (k r N j : ℕ) :
    mismatchWeight k r N j = (N : ℝ) / mass k *
      (k.choose j : ℝ) * 3^j * (krawtchoukBall k r j)^2 := by
  sorry

/-- Theorem 5.2, literal mismatch moment. -/
theorem mismatch_polynomial {L k : ℕ} (h : k ≤ L) (r : ℕ) (ρ : ℝ) :
    convolutionMoment h (ball r) ρ =
      curve (fun j : Fin (k+1) => mismatchWeight k r (L-k+1) j.val) ρ := by
  sorry

/-- Theorem 5.2, exact linear coefficient. -/
theorem mismatch_weight_one (k r N : ℕ) :
    mismatchWeight k r N 1 =
      (N : ℝ) / mass k * k * 3 * (3^r * ((k-1).choose r : ℝ))^2 := by
  sorry

/-- Theorem 5.2, positivity for every proper radius. -/
theorem mismatch_weight_one_pos (k r N : ℕ) (hr : r < k) (hN : 0 < N) :
    0 < mismatchWeight k r N 1 := by
  sorry

/-- Theorem 5.2, strict mismatch calibration. -/
theorem mismatch_strict {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : r < k)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) :
    convolutionMoment h (ball r) σ < convolutionMoment h (ball r) ρ := by
  sorry

/-- Theorem 5.2, sharp full-radius collapse. -/
theorem full_radius_no_signal {L k : ℕ} (h : k ≤ L) (ρ : ℝ) :
    convolutionMoment h (ball k) ρ = 0 := by
  sorry

/-- Theorem 6.1, existence on the attainable interval. -/
theorem curve_inverse_exists {k : ℕ} (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (D : ℝ) (hD0 : 0 ≤ D) (hD1 : D ≤ curve A 0) :
    ∃ ρ ∈ Set.Icc (0:ℝ) 1, curve A ρ = D := by
  sorry

/-- Theorem 6.1, uniqueness by strict monotonicity. -/
theorem curve_strict {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) : curve A σ < curve A ρ := by
  sorry

/-- Theorem 6.1, deterministic inverse error bound. -/
theorem curve_inverse_error {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    |ρ - σ| ≤ |curve A ρ - curve A σ| / (2 * A ⟨1, by omega⟩) := by
  sorry

/-- Theorem 6.1, exact bisection containment. -/
theorem bisect_brackets {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    (D ρ : ℝ) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (heq : curve A ρ = D) (n : ℕ) :
    0 ≤ (bisect A D n).1 ∧ (bisect A D n).1 ≤ ρ ∧
      ρ ≤ (bisect A D n).2 ∧ (bisect A D n).2 ≤ 1 := by
  sorry

/-- Theorem 6.1, exact bisection width. -/
theorem bisect_width {k : ℕ} (A : Fin (k+1) → ℝ) (D : ℝ) (n : ℕ) :
    (bisect A D n).2 - (bisect A D n).1 = (1:ℝ) / 2^n := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_degree (L i a : ℕ) (hi : i+a+1 < L) : degree (lagWord L i a) = 2 := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_embedding {L k : ℕ} (h : k ≤ L) (a : Fin (k-1)) (i : Fin (L-k+1)) :
    embed h i (lagWord k 0 a.val) = lagWord L i.val a.val := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_character {L : ℕ} (i a : ℕ) (hi : i+a+1 < L) (x : Word L) :
    character (lagWord L i a) x =
      baseSign 1 (x ⟨i,by omega⟩) * baseSign 2 (x ⟨i+a+1,hi⟩) := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_projection {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : krawtchoukBall k r 2 ≠ 0)
    (x : Word L) (a : Fin (k-1)) :
    lagProjection h r x a = ∑ i : Fin (L-k+1), character (lagWord L i.val a.val) x := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem projected_eq {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : krawtchoukBall k r 2 ≠ 0)
    (x y : Word L) : projectedScore h r x y = lagScore k x y := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem radius_one_lag (k : ℕ) (hk : 2 ≤ k) : krawtchoukBall k 1 2 ≠ 0 := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem joint_pair {L : ℕ} (ρ : ℝ) (a b c d : Word L) :
    joint ρ (fun x y => (character a x * character b y) * (character c x * character d y)) =
      if wordXor a c = wordXor b d then ρ ^ degree (wordXor a c) else 0 := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_mean {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (u : Triple L k) :
    joint ρ (lagTerm u) = lagMean ρ u := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_coincidence (L i j a u v b : ℕ)
    (hi : i+a+1 < L) (hj : j+a+1 < L) (h : i ≠ j)
    (he : wordXor (lagWord L i a) (lagWord L u b) =
      wordXor (lagWord L j a) (lagWord L v b)) :
    a = b ∧ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem disjoint_lags (L i a u b : ℕ) (hi : i+a+1 < L) (hu : u+b+1 < L)
    (h1 : i ≠ u) (h2 : i+a+1 ≠ u) (h3 : i ≠ u+b+1) (h4 : i+a+1 ≠ u+b+1) :
    degree (wordXor (lagWord L i a) (lagWord L u b)) = 4 := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_covariance {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (u v : Triple L k) :
    joint ρ (fun x y => lagTerm u x y * lagTerm v x y) ≤
      lagMean ρ u * lagMean ρ v + lagBudget v u := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem budget_row {L k : ℕ} (u : Triple L k) :
    ∑ v : Triple L k, lagBudget v u ≤
      2 + if u.2.1 = u.2.2 then ((k-1 : ℕ) : ℝ)*4 else 0 := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem sum_lag_budget (L k : ℕ) :
    ∑ u : Triple L k, ∑ v : Triple L k, lagBudget v u ≤
      2 * ((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ)^2 +
      4 * ((k-1 : ℕ) : ℝ)^2 * ((L-k+1 : ℕ) : ℝ) := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_second {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    joint ρ (fun x y : Word L => (lagTotal k x y)^2) ≤
      (((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ) * ρ^2)^2 +
      (2 * ((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ)^2 +
      4 * ((k-1 : ℕ) : ℝ)^2 * ((L-k+1 : ℕ) : ℝ)) := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem projected_mean {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ : ℝ) :
    joint ρ (projectedScore h r) = ρ^2 := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem projected_mse {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    joint ρ (fun x y => (projectedScore h r x y - ρ^2)^2) ≤
      2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ) := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem projected_tail {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ δ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hd : 0 < δ) :
    joint ρ (fun x y => if δ ≤ |projectedScore h r x y - ρ^2| then 1 else 0) ≤
      (2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ)) / δ^2 := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem root_bound (z ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (clippedRoot z - ρ)^2 ≤ |z - ρ^2| := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem risk_bound {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ ε : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (he : 0 < ε) :
    lagRisk h r ρ ε ≤ (2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ)) / ε^4 := by
  sorry

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem estimator_consistent (L k r : ℕ → ℕ) (h : ∀ m, k m ≤ L m)
    (hk : ∀ m, 2 ≤ k m) (hr : ∀ m, krawtchoukBall (k m) (r m) 2 ≠ 0)
    (hm : Filter.Tendsto (fun m => k m - 1) Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m => L m - k m + 1) Filter.atTop Filter.atTop)
    (ρ ε : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (he : 0 < ε) :
    Filter.Tendsto (fun m => lagRisk (h m) (r m) ρ ε) Filter.atTop (nhds 0) := by
  sorry

end KernelCalibrationChallenge
