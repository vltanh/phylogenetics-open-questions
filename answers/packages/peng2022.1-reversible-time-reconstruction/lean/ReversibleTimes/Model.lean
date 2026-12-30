module

public import ReversibleTimes.Matrices

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator
namespace ReversibleTimes

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- Detailed balance and the ordinary Markov semigroup reduce two-tip pruning. -/
theorem gene_pair_semigroup (π : κ → ℝ) (K : ℝ → Matrix κ κ ℝ)
    (hrev : ∀ u i j, π i * K u i j = π j * K u j i)
    (hsemi : ∀ u v i j, ∑ r, K u i r * K v r j = K (u + v) i j)
    (t : ℝ) (i j : κ) : genePair π (K t) i j = π i * K (2 * t) i j := by
  unfold genePair
  have he : ∀ r, π r * K t r i * K t r j = π i * (K t i r * K t r j) := by
    intro r
    rw [hrev t r i]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, hsemi, show t + t = 2 * t by ring]

omit [DecidableEq κ] in
theorem gene_pair_marginal (π : κ → ℝ) (K : Matrix κ κ ℝ)
    (hrow : ∀ i, ∑ j, K i j = 1)
    (hstat : ∀ j, ∑ i, π i * K i j = π j) (i : κ) :
    ∑ j, genePair π K i j = π i := by
  unfold genePair
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hrow, mul_one]
  exact hstat i

omit [Fintype κ] [DecidableEq κ] in
theorem symmetrize_inverse (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) : unsymmetrize π (symmetrize π Q) = Q := by
  ext i j
  dsimp [unsymmetrize, symmetrize]
  field_simp [(Real.sqrt_pos.2 (hπ i)).ne', (Real.sqrt_pos.2 (hπ j)).ne']

omit [Fintype κ] [DecidableEq κ] in
theorem symmetrize_diagonal (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) (i : κ) : symmetrize π Q i i = Q i i := by
  dsimp [symmetrize]
  field_simp [(Real.sqrt_pos.2 (hπ i)).ne']

omit [DecidableEq κ] in
theorem normalized_rate_preserved (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (Q : Matrix κ κ ℝ) : weightedRate π (symmetrize π Q) = weightedRate π Q := by
  unfold weightedRate
  simp_rw [symmetrize_diagonal π hπ]

/-- The standard finite-dimensional spectral theorem is used here, with no simple-spectrum rule. -/
theorem cfc_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (f : ℝ → ℝ) (i j : κ) :
    (cfc f S) i j = ∑ k,
      (hS.eigenvectorUnitary : Matrix κ κ ℝ) i k * f (hS.eigenvalues k) *
        (hS.eigenvectorUnitary : Matrix κ κ ℝ) j k := by
  rw [hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal]
  simp [Function.comp_def, Matrix.star_apply]

theorem integrate_cfc_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (f : ℝ → ℝ → ℝ)
    (hf : ∀ k, IntegrableOn (fun x => f x (hS.eigenvalues k)) (Ioi 0))
    (i j : κ) :
    (∫ x : ℝ in Ioi 0, (cfc (f x) S) i j) =
      (cfc (fun z => ∫ x : ℝ in Ioi 0, f x z) S) i j := by
  simp_rw [cfc_entry S hS]
  rw [integral_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_mul_const, integral_const_mul]
  · intro k hk
    exact ((hf k).const_mul _).mul_const _

theorem pair_density_integrable {c z : ℝ} (hc : 0 < c) (hz : z ≤ 0) (t : ℝ) :
    IntegrableOn
      (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (2 * (t + x) * z)) (Ioi 0) := by
  have he : (fun x : ℝ => c * Real.exp (-c * x) * Real.exp (2 * (t + x) * z)) =
      (fun x => (c * Real.exp (2 * t * z)) * Real.exp ((-c + 2 * z) * x)) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    rw [show -c*x + 2*(t+x)*z = 2*t*z + (-c+2*z)*x by ring, Real.exp_add, ← mul_assoc]
  rw [he]
  exact (integrableOn_exp_mul_Ioi (by linarith : -c + 2 * z < 0) 0).const_mul _

theorem pair_density_integral (z θ t : ℝ) :
    (∫ x : ℝ in Ioi 0,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        Real.exp (2 * (t + x) * z)) = pairHistory (-z) θ t := by
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        Real.exp (2 * (t + x) * z)) =
      (fun x => Real.exp (-2 * -z * t) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          Real.exp (-(2 * -z) * x))) := by
    funext x
    rw [show 2 * (t + x) * z = -2 * -z * t + -(2 * -z) * x by ring,
      Real.exp_add]
    ring
  rw [he, integral_const_mul]
  rfl

theorem integrated_matrix_entry_integrable (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0)
    (t : ℝ) (i j : κ) :
    IntegrableOn (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) (Ioi 0) := by
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) =
      (fun x => ∑ k,
        (hS.eigenvectorUnitary : Matrix κ κ ℝ) i k *
          (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
            Real.exp (2 * (t + x) * hS.eigenvalues k)) *
          (hS.eigenvectorUnitary : Matrix κ κ ℝ) j k) := by
    funext x
    rw [cfc_entry S hS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  apply integrable_finsetSum Finset.univ
  intro k hk
  exact ((pair_density_integrable (div_pos (by norm_num) hθ)
    (hs _ (hS.eigenvalues_mem_spectrum_real k)) t).const_mul _).mul_const _

theorem integrated_matrix_entry (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0)
    (t : ℝ) (i j : κ) :
    (∫ x : ℝ in Ioi 0,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) =
      integratedPair S θ t i j := by
  have he : ∀ x : ℝ,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j =
      (cfc (fun z : ℝ => coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        Real.exp (2 * (t + x) * z)) S) i j := by
    intro x
    rw [cfc_const_mul _ _ S (S.finite_real_spectrum.continuousOn _)]
    rfl
  simp_rw [he]
  rw [integrate_cfc_entry S hS _ (fun k =>
    pair_density_integrable (div_pos (by norm_num) hθ)
      (hs _ (hS.eigenvalues_mem_spectrum_real k)) t)]
  simp_rw [pair_density_integral]
  rfl

/-- The spectral relation is the ordinary reversible transition-semigroup identity.
The conclusion integrates actual two-tip pruning probabilities, not expected branch lengths. -/
theorem observed_pair_exact (π : κ → ℝ) (hπ : ∀ i, 0 < π i)
    (K : ℝ → Matrix κ κ ℝ) (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (hrev : ∀ u i j, π i * K u i j = π j * K u j i)
    (hsemi : ∀ u v i j, ∑ r, K u i r * K v r j = K (u + v) i j)
    (hspectral : ∀ u i j, π i * K u i j =
      (Real.sqrt (π i) * Real.sqrt (π j)) *
        (cfc (fun z : ℝ => Real.exp (u * z)) S) i j)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) :
    whiten π (observedPair π K θ t) = pairOperator S θ t := by
  ext i j
  have hi : Real.sqrt (π i) ≠ 0 := (Real.sqrt_pos.2 (hπ i)).ne'
  have hj : Real.sqrt (π j) ≠ 0 := (Real.sqrt_pos.2 (hπ j)).ne'
  have he : ∀ x : ℝ,
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        genePair π (K (t + x)) i j =
      (Real.sqrt (π i) * Real.sqrt (π j)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j) := by
    intro x
    rw [gene_pair_semigroup π K hrev hsemi, hspectral]
    ring
  dsimp [whiten, observedPair]
  simp_rw [he]
  rw [integral_const_mul, integrated_matrix_entry S hS hθ hs,
    integrated_pair_exact S hθ hs]
  field_simp [hi, hj]

omit [DecidableEq κ] in
/-- The one-tip frequencies are the marginals of the observed pair distribution.
Integrability is obtained, for reversible finite-state kernels, by the preceding finite spectral
sum and `pair_density_integrable`; the statement also applies to any integrable stationary kernel. -/
theorem observed_pair_marginal (π : κ → ℝ) (K : ℝ → Matrix κ κ ℝ)
    (hrow : ∀ u i, ∑ j, K u i j = 1)
    (hstat : ∀ u j, ∑ i, π i * K u i j = π j)
    {θ : ℝ} (hθ : 0 < θ) (t : ℝ) (i : κ)
    (hint : ∀ j, IntegrableOn (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        genePair π (K (t + x)) i j) (Ioi 0)) :
    ∑ j, observedPair π K θ t i j = π i := by
  unfold observedPair
  rw [← integral_finsetSum Finset.univ (fun j hj => hint j)]
  simp_rw [← Finset.mul_sum, gene_pair_marginal π _ (hrow _) (hstat _)]
  have hcpos : 0 < coalescentRate θ := div_pos (by norm_num) hθ
  rw [integral_mul_const, integral_const_mul, exponential_tail hcpos]
  have hc : coalescentRate θ ≠ 0 := ne_of_gt (div_pos (by norm_num) hθ)
  field_simp [hc]

/-- The finite reversible spectral expansion discharges the marginal's integrability premise. -/
theorem reversible_pair_marginal (π : κ → ℝ)
    (K : ℝ → Matrix κ κ ℝ) (S : Matrix κ κ ℝ) (hS : S.IsHermitian)
    (hrow : ∀ u i, ∑ j, K u i j = 1)
    (hstat : ∀ u j, ∑ i, π i * K u i j = π j)
    (hrev : ∀ u i j, π i * K u i j = π j * K u j i)
    (hsemi : ∀ u v i j, ∑ r, K u i r * K v r j = K (u + v) i j)
    (hspectral : ∀ u i j, π i * K u i j =
      (Real.sqrt (π i) * Real.sqrt (π j)) *
        (cfc (fun z : ℝ => Real.exp (u * z)) S) i j)
    {θ : ℝ} (hθ : 0 < θ) (hs : ∀ z ∈ spectrum ℝ S, z ≤ 0) (t : ℝ) (i : κ) :
    ∑ j, observedPair π K θ t i j = π i := by
  apply observed_pair_marginal π K hrow hstat hθ t i
  intro j
  have he : (fun x : ℝ =>
      coalescentRate θ * Real.exp (-coalescentRate θ * x) *
        genePair π (K (t + x)) i j) =
      (fun x => (Real.sqrt (π i) * Real.sqrt (π j)) *
        (coalescentRate θ * Real.exp (-coalescentRate θ * x) *
          (cfc (fun z : ℝ => Real.exp (2 * (t + x) * z)) S) i j)) := by
    funext x
    rw [gene_pair_semigroup π K hrev hsemi, hspectral]
    ring
  rw [he]
  exact (integrated_matrix_entry_integrable S hS hθ hs t i j).const_mul _

end ReversibleTimes
