import KernelCalibration.Main

/-! Exact copies of the Challenge statements, with proof terms from the library. -/

namespace KernelCalibrationChallenge

open KernelCalibration
open scoped BigOperators

/-- Lemma 3.1, character orthogonality. -/
theorem character_orthogonal {n : ℕ} (a b : Word n) :
    (∑ x : Word n, character a x * character b x) = if a = b then mass n else 0 := by
  exact KernelCalibration.character_orthogonal a b

/-- Lemma 3.1, Fourier inversion. -/
theorem fourier_inversion {n : ℕ} (f : Word n → ℝ) (x : Word n) :
    (∑ a : Word n, coefficient f a * character a x) = f x := by
  exact KernelCalibration.fourier_inversion f x

/-- Lemma 3.1, literal substitution eigenfunction. -/
theorem noise_character {n : ℕ} (ρ : ℝ) (a x : Word n) :
    noise ρ (character a) x = ρ ^ degree a * character a x := by
  exact KernelCalibration.noise_character ρ a x

/-- Lemma 3.1, vector distance moment. -/
theorem expected_distance_formula {n d : ℕ} (ρ : ℝ) (f : Word n → Fin d → ℝ) :
    expectedDistance ρ f =
      2 * ∑ a : Word n, energy f a * (1 - ρ ^ degree a) := by
  exact KernelCalibration.expected_distance_formula ρ f

/-- Theorem 3.2, exact overlapping-window coefficients. -/
theorem profile_coefficient {L k d : ℕ} (h : k ≤ L) (φ : Word k → Fin d → ℝ)
    (z : Fin d) (b : Word L) :
    coefficient (fun x => profile h φ x z) b =
      pooled h (coefficient (fun w => φ w z)) b := by
  exact KernelCalibration.profile_coefficient h φ z b

/-- Theorem 3.2, degree bound. -/
theorem profile_no_high_degree {L k d : ℕ} (h : k ≤ L)
    (φ : Word k → Fin d → ℝ) (z : Fin d) (b : Word L) (hb : k < degree b) :
    coefficient (fun x => profile h φ x z) b = 0 := by
  exact KernelCalibration.profile_no_high_degree h φ z b hb

/-- Theorem 3.2, exact finite-window moment. -/
theorem profile_moment_formula {L k d : ℕ} (h : k ≤ L)
    (φ : Word k → Fin d → ℝ) (ρ : ℝ) :
    expectedDistance ρ (profile h φ) =
      2 * ∑ b : Word L,
        (∑ z : Fin d, (pooled h (coefficient (fun w => φ w z)) b)^2) *
          (1 - ρ ^ degree b) := by
  exact KernelCalibration.profile_moment_formula h φ ρ

/-- Theorem 3.2, zero-signal characterization. -/
theorem vector_constant_iff_energy {n d : ℕ} (f : Word n → Fin d → ℝ) :
    (∃ c : Fin d → ℝ, ∀ x z, f x z = c z) ↔
      (∀ a : Word n, a ≠ zeroWord n → energy f a = 0) := by
  exact KernelCalibration.vector_constant_iff_energy f

/-- Theorem 3.2, strict calibration for a nonconstant profile. -/
theorem feature_moment_strict {n d : ℕ} (f : Word n → Fin d → ℝ)
    (hf : ¬ ∃ c : Fin d → ℝ, ∀ x z, f x z = c z)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) :
    expectedDistance σ f < expectedDistance ρ f := by
  exact KernelCalibration.feature_moment_strict f hf hρ hrs

/-- Theorem 3.2, constant profile has zero distance. -/
theorem constant_feature_zero {n d : ℕ} (f : Word n → Fin d → ℝ)
    (hf : ∃ c : Fin d → ℝ, ∀ x z, f x z = c z) (ρ : ℝ) :
    expectedDistance ρ f = 0 := by
  exact KernelCalibration.constant_feature_zero f hf ρ

/-- Proposition 3.3, exact interval intersection. -/
theorem interval_overlap_count (N i j : ℕ) :
    ((Finset.Ico i (i+N)) ∩ (Finset.Ico j (j+N))).card = overlap N i j := by
  exact KernelCalibration.interval_overlap_count N i j

/-- Proposition 3.3, Gram identity. -/
theorem overlap_as_squares (N m : ℕ) (c : Fin m → ℝ) :
    overlapForm N m c =
      ∑ p ∈ Finset.range (N+m), (intervalPool N m c p)^2 := by
  exact KernelCalibration.overlap_as_squares N m c

/-- Proposition 3.3, positive definiteness. -/
theorem overlap_positive_definite (N m : ℕ) (hN : 0 < N) (c : Fin m → ℝ)
    (hc : ∃ j, c j ≠ 0) : 0 < overlapForm N m c := by
  exact KernelCalibration.overlap_positive_definite N m hN c hc

/-- Theorem 4.1, nonzero shifted patterns are distinct. -/
theorem shifted_patterns_distinct {L k : ℕ} (h : k ≤ L) (a : Word k)
    (ha : a ≠ zeroWord k) :
    Function.Injective (fun i : Fin (L - k + 1) => embed h i a) := by
  exact KernelCalibration.shifted_patterns_distinct h a ha

/-- Theorem 4.1, cross-window cancellation. -/
theorem shifted_character_moment {L k : ℕ} (h : k ≤ L) (a : Word k) (ρ : ℝ) :
    scalarMoment ρ (fun x : Word L => ∑ i : Fin (L - k + 1),
      character a (window h i x)) =
        2 * (L - k + 1 : ℕ) * (1 - ρ ^ degree a) := by
  exact KernelCalibration.shifted_character_moment h a ρ

/-- Theorem 4.1, convolution calibration. -/
theorem convolution_moment_formula {L k : ℕ} (h : k ≤ L)
    (g : Word k → ℝ) (ρ : ℝ) :
    convolutionMoment h g ρ = 2 * (L - k + 1 : ℕ) * mass k *
      ∑ a : Word k, (coefficient g a)^2 * (1 - ρ ^ degree a) := by
  exact KernelCalibration.convolution_moment_formula h g ρ

/-- Section 5, literal Hamming-ball feature. -/
theorem ball_feature_is_mismatch {k : ℕ} (r : ℕ) (w z : Word k) :
    convolutionFeature (ball r) w z = if hamming w z ≤ r then 1 else 0 := by
  exact KernelCalibration.ball_feature_is_mismatch r w z

/-- Lemma 5.1, exact ball eigenvalues. -/
theorem ball_eigenvalue_krawtchouk {k : ℕ} (r : ℕ) (a : Word k) :
    ballEigenvalue r a = krawtchoukBall k r (degree a) := by
  exact KernelCalibration.ball_eigenvalue_krawtchouk r a

/-- Lemma 5.1, character multiplicities. -/
theorem word_weight_multiplicity (k j : ℕ) :
    (∑ a : Word k, if degree a = j then (1 : ℝ) else 0) =
      (k.choose j : ℝ) * 3^j := by
  exact KernelCalibration.word_weight_multiplicity k j

/-- Lemma 5.1, weight-one telescoping identity. -/
theorem krawtchouk_weight_one (k r : ℕ) :
    krawtchoukBall k r 1 = 3^r * ((k-1).choose r : ℝ) := by
  exact KernelCalibration.krawtchouk_weight_one k r

/-- Theorem 5.2, closed spectral weights. -/
theorem mismatch_weight_closed (k r N j : ℕ) :
    mismatchWeight k r N j = (N : ℝ) / mass k *
      (k.choose j : ℝ) * 3^j * (krawtchoukBall k r j)^2 := by
  exact KernelCalibration.mismatch_weight_closed k r N j

/-- Theorem 5.2, literal mismatch moment. -/
theorem mismatch_polynomial {L k : ℕ} (h : k ≤ L) (r : ℕ) (ρ : ℝ) :
    convolutionMoment h (ball r) ρ =
      curve (fun j : Fin (k+1) => mismatchWeight k r (L-k+1) j.val) ρ := by
  exact KernelCalibration.mismatch_polynomial h r ρ

/-- Theorem 5.2, exact linear coefficient. -/
theorem mismatch_weight_one (k r N : ℕ) :
    mismatchWeight k r N 1 =
      (N : ℝ) / mass k * k * 3 * (3^r * ((k-1).choose r : ℝ))^2 := by
  exact KernelCalibration.mismatch_weight_one k r N

/-- Theorem 5.2, positivity for every proper radius. -/
theorem mismatch_weight_one_pos (k r N : ℕ) (hr : r < k) (hN : 0 < N) :
    0 < mismatchWeight k r N 1 := by
  exact KernelCalibration.mismatch_weight_one_pos k r N hr hN

/-- Theorem 5.2, strict mismatch calibration. -/
theorem mismatch_strict {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : r < k)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) :
    convolutionMoment h (ball r) σ < convolutionMoment h (ball r) ρ := by
  exact KernelCalibration.mismatch_strict h r hr hρ hrs

/-- Theorem 5.2, sharp full-radius collapse. -/
theorem full_radius_no_signal {L k : ℕ} (h : k ≤ L) (ρ : ℝ) :
    convolutionMoment h (ball k) ρ = 0 := by
  exact KernelCalibration.full_radius_no_signal h ρ

/-- Theorem 6.1, existence on the attainable interval. -/
theorem curve_inverse_exists {k : ℕ} (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (D : ℝ) (hD0 : 0 ≤ D) (hD1 : D ≤ curve A 0) :
    ∃ ρ ∈ Set.Icc (0:ℝ) 1, curve A ρ = D := by
  exact KernelCalibration.curve_inverse_exists A hA D hD0 hD1

/-- Theorem 6.1, uniqueness by strict monotonicity. -/
theorem curve_strict {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hrs : ρ < σ) : curve A σ < curve A ρ := by
  exact KernelCalibration.curve_strict hk A hA h1 hρ hrs

/-- Theorem 6.1, deterministic inverse error bound. -/
theorem curve_inverse_error {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    |ρ - σ| ≤ |curve A ρ - curve A σ| / (2 * A ⟨1, by omega⟩) := by
  exact KernelCalibration.curve_inverse_error hk A hA h1 hρ hσ

/-- Theorem 6.1, exact bisection containment. -/
theorem bisect_brackets {k : ℕ} (hk : 0 < k) (A : Fin (k+1) → ℝ)
    (hA : ∀ r, 0 ≤ A r) (h1 : 0 < A ⟨1, by omega⟩)
    (D ρ : ℝ) (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (heq : curve A ρ = D) (n : ℕ) :
    0 ≤ (bisect A D n).1 ∧ (bisect A D n).1 ≤ ρ ∧
      ρ ≤ (bisect A D n).2 ∧ (bisect A D n).2 ≤ 1 := by
  exact KernelCalibration.bisect_brackets hk A hA h1 D ρ hρ heq n

/-- Theorem 6.1, exact bisection width. -/
theorem bisect_width {k : ℕ} (A : Fin (k+1) → ℝ) (D : ℝ) (n : ℕ) :
    (bisect A D n).2 - (bisect A D n).1 = (1:ℝ) / 2^n := by
  exact KernelCalibration.bisect_width A D n

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_degree (L i a : ℕ) (hi : i+a+1 < L) : degree (lagWord L i a) = 2 := by
  exact KernelCalibration.lag_degree L i a hi

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_embedding {L k : ℕ} (h : k ≤ L) (a : Fin (k-1)) (i : Fin (L-k+1)) :
    embed h i (lagWord k 0 a.val) = lagWord L i.val a.val := by
  exact KernelCalibration.lag_embedding h a i

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_character {L : ℕ} (i a : ℕ) (hi : i+a+1 < L) (x : Word L) :
    character (lagWord L i a) x =
      baseSign 1 (x ⟨i,by omega⟩) * baseSign 2 (x ⟨i+a+1,hi⟩) := by
  exact KernelCalibration.lag_character i a hi x

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_projection {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : krawtchoukBall k r 2 ≠ 0)
    (x : Word L) (a : Fin (k-1)) :
    lagProjection h r x a = ∑ i : Fin (L-k+1), character (lagWord L i.val a.val) x := by
  exact KernelCalibration.lag_projection h r hr x a

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem projected_eq {L k : ℕ} (h : k ≤ L) (r : ℕ) (hr : krawtchoukBall k r 2 ≠ 0)
    (x y : Word L) : projectedScore h r x y = lagScore k x y := by
  exact KernelCalibration.projected_eq h r hr x y

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem radius_one_lag (k : ℕ) (hk : 2 ≤ k) : krawtchoukBall k 1 2 ≠ 0 := by
  exact KernelCalibration.radius_one_lag k hk

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem joint_pair {L : ℕ} (ρ : ℝ) (a b c d : Word L) :
    joint ρ (fun x y => (character a x * character b y) * (character c x * character d y)) =
      if wordXor a c = wordXor b d then ρ ^ degree (wordXor a c) else 0 := by
  exact KernelCalibration.joint_pair ρ a b c d

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_mean {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (u : Triple L k) :
    joint ρ (lagTerm u) = lagMean ρ u := by
  exact KernelCalibration.lag_mean h ρ u

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_coincidence (L i j a u v b : ℕ)
    (hi : i+a+1 < L) (hj : j+a+1 < L) (h : i ≠ j)
    (he : wordXor (lagWord L i a) (lagWord L u b) =
      wordXor (lagWord L j a) (lagWord L v b)) :
    a = b ∧ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) := by
  exact KernelCalibration.lag_coincidence L i j a u v b hi hj h he

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem disjoint_lags (L i a u b : ℕ) (hi : i+a+1 < L) (hu : u+b+1 < L)
    (h1 : i ≠ u) (h2 : i+a+1 ≠ u) (h3 : i ≠ u+b+1) (h4 : i+a+1 ≠ u+b+1) :
    degree (wordXor (lagWord L i a) (lagWord L u b)) = 4 := by
  exact KernelCalibration.disjoint_lags L i a u b hi hu h1 h2 h3 h4

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_covariance {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (u v : Triple L k) :
    joint ρ (fun x y => lagTerm u x y * lagTerm v x y) ≤
      lagMean ρ u * lagMean ρ v + lagBudget v u := by
  exact KernelCalibration.lag_covariance h ρ h0 h1 u v

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem budget_row {L k : ℕ} (u : Triple L k) :
    ∑ v : Triple L k, lagBudget v u ≤
      2 + if u.2.1 = u.2.2 then ((k-1 : ℕ) : ℝ)*4 else 0 := by
  exact KernelCalibration.budget_row u

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem sum_lag_budget (L k : ℕ) :
    ∑ u : Triple L k, ∑ v : Triple L k, lagBudget v u ≤
      2 * ((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ)^2 +
      4 * ((k-1 : ℕ) : ℝ)^2 * ((L-k+1 : ℕ) : ℝ) := by
  exact KernelCalibration.sum_lag_budget L k

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem lag_second {L k : ℕ} (h : k ≤ L) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    joint ρ (fun x y : Word L => (lagTotal k x y)^2) ≤
      (((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ) * ρ^2)^2 +
      (2 * ((k-1 : ℕ) : ℝ) * ((L-k+1 : ℕ) : ℝ)^2 +
      4 * ((k-1 : ℕ) : ℝ)^2 * ((L-k+1 : ℕ) : ℝ)) := by
  exact KernelCalibration.lag_second h ρ h0 h1

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem projected_mean {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ : ℝ) :
    joint ρ (projectedScore h r) = ρ^2 := by
  exact KernelCalibration.projected_mean h hk r hr ρ

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem projected_mse {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    joint ρ (fun x y => (projectedScore h r x y - ρ^2)^2) ≤
      2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ) := by
  exact KernelCalibration.projected_mse h hk r hr ρ h0 h1

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem projected_tail {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ δ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hd : 0 < δ) :
    joint ρ (fun x y => if δ ≤ |projectedScore h r x y - ρ^2| then 1 else 0) ≤
      (2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ)) / δ^2 := by
  exact KernelCalibration.projected_tail h hk r hr ρ δ h0 h1 hd

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem root_bound (z ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (clippedRoot z - ρ)^2 ≤ |z - ρ^2| := by
  exact KernelCalibration.root_bound z ρ h0 h1

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem risk_bound {L k : ℕ} (h : k ≤ L) (hk : 2 ≤ k) (r : ℕ)
    (hr : krawtchoukBall k r 2 ≠ 0) (ρ ε : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (he : 0 < ε) :
    lagRisk h r ρ ε ≤ (2 / ((k-1 : ℕ) : ℝ) + 4 / ((L-k+1 : ℕ) : ℝ)) / ε^4 := by
  exact KernelCalibration.risk_bound h hk r hr ρ ε h0 h1 he

/-- Theorem 7.1, mismatch projections and estimation from one sequence pair. -/
theorem estimator_consistent (L k r : ℕ → ℕ) (h : ∀ m, k m ≤ L m)
    (hk : ∀ m, 2 ≤ k m) (hr : ∀ m, krawtchoukBall (k m) (r m) 2 ≠ 0)
    (hm : Filter.Tendsto (fun m => k m - 1) Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto (fun m => L m - k m + 1) Filter.atTop Filter.atTop)
    (ρ ε : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (he : 0 < ε) :
    Filter.Tendsto (fun m => lagRisk (h m) (r m) ρ ε) Filter.atTop (nhds 0) := by
  exact KernelCalibration.estimator_consistent L k r h hk hr hm hn ρ ε h0 h1 he

end KernelCalibrationChallenge
