import BurstPipes.Finite

namespace BurstPipes

open scoped BigOperators

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem reset_one (π : Law A) (x : A) : reset π 1 (by norm_num) (by norm_num) x = point x := by
  apply Law.ext_mass
  intro y
  simp [reset, resetMass, point]

/-- Lemma 2.2(a): reset channels form a multiplicative semigroup. -/
theorem reset_comp (π : Law A) {α β : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (x : A) :
    mix (reset π α hα hα' x) (reset π β hβ hβ') =
      reset π (α * β) (mul_nonneg hα hβ)
        (by calc
          α * β ≤ 1 * β := mul_le_mul_of_nonneg_right hα' hβ
          _ ≤ 1 := by simpa using hβ') x := by
  apply Law.ext_mass
  intro z
  change (∑ y, resetMass π α x y * resetMass π β y z) = resetMass π (α * β) x z
  have he : ∀ y, resetMass π α x y * resetMass π β y z =
      (1 - β) * π.mass z * resetMass π α x y +
        β * (if y = z then resetMass π α x y else 0) := by
    intro y
    by_cases hy : y = z <;> simp [resetMass, hy] <;> ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  have ht : ∑ y, resetMass π α x y = 1 := (reset π α hα hα' x).total
  rw [ht]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold resetMass
  ring

theorem chain_eq_reset (π : Law A) {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1)
    (n : ℕ) (x : A) :
    chain π retention hRetention hRetention' n x =
      reset π (retention ^ n) (pow_nonneg hRetention n) (pow_le_one₀ hRetention hRetention') x := by
  induction n with
  | zero => simpa only [chain, pow_zero] using (reset_one π x).symm
  | succ n ih =>
    rw [chain, ih, reset_comp]
    simp only [pow_succ]

theorem stationaryCost_nonneg (π : Law A) : 0 ≤ stationaryCost π :=
  Finset.sum_nonneg fun x _ => inv_nonneg.mpr (π.nonneg x)

theorem inverse_le_cost (π : Law A) (x : A) : (π.mass x)⁻¹ ≤ stationaryCost π := by
  exact Finset.single_le_sum (fun y _ => inv_nonneg.mpr (π.nonneg y)) (Finset.mem_univ x)

theorem reset_chi_identity (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    (α : ℝ) (x : A) :
    (∑ y, (resetMass π α x y - π.mass y) ^ 2 / π.mass y) =
      α ^ 2 * ((π.mass x)⁻¹ - 1) := by
  have he : ∀ y, (resetMass π α x y - π.mass y) ^ 2 / π.mass y =
      α ^ 2 * (π.mass y + (if x = y then (π.mass x)⁻¹ - 2 else 0)) := by
    intro y
    by_cases hy : x = y
    · subst y
      simp only [resetMass, if_true]
      field_simp [ne_of_gt (hπ x)]
      ring
    · simp only [resetMass, hy, if_false, mul_zero, add_zero]
      field_simp [ne_of_gt (hπ y)]
      ring
  simp only [he, ← Finset.mul_sum, Finset.sum_add_distrib, π.total]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- Lemma 2.2(b): a uniform one-coordinate Hellinger bound. -/
theorem reset_hsq_le (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (x : A) :
    hsq (reset π α hα hα' x) π ≤ stationaryCost π * α ^ 2 := by
  calc
    _ ≤ ∑ y, (resetMass π α x y - π.mass y) ^ 2 / π.mass y := by
      apply Finset.sum_le_sum
      intro y _
      exact sqrt_difference_sq_le ((reset π α hα hα' x).nonneg y) (hπ y)
    _ = α ^ 2 * ((π.mass x)⁻¹ - 1) := reset_chi_identity π hπ α x
    _ ≤ α ^ 2 * stationaryCost π := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg α)
      linarith [inverse_le_cost π x]
    _ = _ := by ring

theorem productRows_hsq_le (π : Law A) (K : A → Law A) (D : ℝ)
    (hK : ∀ x, hsq (K x) π ≤ D) (n : ℕ) (x : Word A n) :
    hsq (productRows K n x) (productLaw π n) ≤ n * D := by
  induction n with
  | zero => simp [productRows, productLaw, hsq]
  | succ n ih =>
    calc
      _ ≤ hsq (K x.1) π + hsq (productRows K n x.2) (productLaw π n) :=
        hsq_tensor_le _ _ _ _
      _ ≤ D + n * D := add_le_add (hK x.1) (ih x.2)
      _ = (n + 1 : ℕ) * D := by push_cast; ring

/-- Lemma 2.3: a uniform bound for one arbitrary, possibly correlated head law. -/
theorem pipe_observation_l1_sq (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (n ell : ℕ)
    (w : Law (Word A n)) :
    l1 (pipeObservation π retention hRetention hRetention' n ell w) (productLaw π n) ^ 2 ≤
      4 * n * stationaryCost π * retention ^ (2 * ell) := by
  apply l1_sq_mix_le
  intro x
  have hK : ∀ a, hsq (chain π retention hRetention hRetention' ell a) π ≤ stationaryCost π * (retention ^ ell) ^ 2 := by
    intro a
    rw [chain_eq_reset]
    exact reset_hsq_le π hπ _ _ a
  have hp := productRows_hsq_le π _ _ hK n x
  have hl := l1_sq_le_four_hsq (productRows (chain π retention hRetention hRetention' ell) n x) (productLaw π n)
  have he : (retention ^ ell) ^ 2 = retention ^ (2 * ell) := by rw [← pow_mul, Nat.mul_comm]
  rw [he] at hp
  nlinarith

/-- Theorem 2.4: terminal pipes erase arbitrary correlations among their heads. -/
theorem pipe_observations_tv_sq (π : Law A) (hπ : ∀ x, 0 < π.mass x)
    {retention : ℝ} (hRetention : 0 ≤ retention) (hRetention' : retention ≤ 1) (n ell : ℕ)
    (u v : Law (Word A n)) :
    tv (pipeObservation π retention hRetention hRetention' n ell u) (pipeObservation π retention hRetention hRetention' n ell v) ^ 2 ≤
      4 * n * stationaryCost π * retention ^ (2 * ell) := by
  let P := pipeObservation π retention hRetention hRetention' n ell u
  let Q := pipeObservation π retention hRetention hRetention' n ell v
  let R := productLaw π n
  have hu := pipe_observation_l1_sq π hπ hRetention hRetention' n ell u
  have hv := pipe_observation_l1_sq π hπ hRetention hRetention' n ell v
  change l1 P R ^ 2 ≤ _ at hu
  change l1 Q R ^ 2 ≤ _ at hv
  have ht : l1 P Q ≤ l1 P R + l1 Q R := by
    simpa only [l1_comm Q R] using l1_triangle P R Q
  have hp := l1_nonneg P Q
  have hr := l1_nonneg P R
  have hq := l1_nonneg Q R
  have hs : l1 P Q ^ 2 ≤ (l1 P R + l1 Q R) ^ 2 :=
    (sq_le_sq₀ hp (add_nonneg hr hq)).mpr ht
  change (l1 P Q / 2) ^ 2 ≤ _
  nlinarith [sq_nonneg (l1 P R - l1 Q R)]

end BurstPipes
