module

public import WeightedMaxZ.Defs

@[expose] public section

namespace WeightedMaxZ

open scoped BigOperators
noncomputable section

variable {I K A : Type*} [Fintype I] [Fintype K] [Fintype A]
  [DecidableEq A] [DecidableEq K]

private theorem spectral_sum (B : SpectralBasis A K) (f g : A → ℝ) (F : K → ℝ) :
    (∑ a, ∑ b, B.pi a * B.pi b *
      (∑ k, F k * B.phi k a * B.phi k b) * f a * g b) =
    ∑ k, coefficient B f k * coefficient B g k * F k := by
  classical
  unfold coefficient
  calc
    _ = ∑ a, ∑ b, ∑ k,
        B.pi a * B.pi b * (F k * B.phi k a * B.phi k b) * f a * g b := by
      simp only [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ a, ∑ k, ∑ b,
        B.pi a * B.pi b * (F k * B.phi k a * B.phi k b) * f a * g b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ b,
        B.pi a * B.pi b * (F k * B.phi k a * B.phi k b) * f a * g b :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have hs (a : A) :
          (∑ b, B.pi a * B.pi b * (F k * B.phi k a * B.phi k b) * f a * g b) =
          (B.pi a * f a * B.phi k a) * (∑ b, B.pi b * g b * B.phi k b) * F k := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _
        ring
      simp_rw [hs]
      rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Paper Lemma 1(a): expand the literal two-leaf joint law. -/
theorem pair_covariance_spectral (B : SpectralBasis A K) (rate : K → ℝ)
    (t : ℝ) (f g : A → ℝ) :
    pairCovariance B rate t f g =
      ∑ k, coefficient B f k * coefficient B g k * Real.exp (-(rate k * t)) := by
  unfold pairCovariance pairKernel
  calc
    _ = ∑ a, ∑ b, B.pi a * B.pi b *
        (∑ k, Real.exp (-(rate k * t)) * B.phi k a * B.phi k b) * f a * g b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := spectral_sum B f g _

/-- Paper Lemma 1(b): the one-site covariance is the ordinary spectral inner product. -/
theorem iid_covariance_spectral (B : SpectralBasis A K) (f g : A → ℝ) :
    iidCovariance B f g = ∑ k, coefficient B f k * coefficient B g k := by
  classical
  have h := spectral_sum B f g (fun _ => (1 : ℝ))
  simp only [one_mul, mul_one] at h
  rw [← h]
  simp_rw [B.complete]
  unfold iidCovariance mean
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    simp [ite_mul]
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

/-- Paper Theorem 2: the covariance of the actual weighted residue profile. -/
theorem raw_covariance_spectral (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (f g : A → ℝ) :
    rawCovariance B rate w d f g =
      ∑ k, coefficient B f k * coefficient B g k * factor w d (rate k) := by
  classical
  unfold rawCovariance
  simp_rw [pair_covariance_spectral, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, w i * w j *
        (coefficient B f k * coefficient B g k * Real.exp (-(rate k * d i j))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, w i * w j *
        (coefficient B f k * coefficient B g k * Real.exp (-(rate k * d i j))) :=
      Finset.sum_comm
    _ = _ := by
      unfold factor
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem raw_variance_spectral (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (f : A → ℝ) :
    rawCovariance B rate w d f f =
      modalVariance (fun k => factor w d (rate k)) (coefficient B f) := by
  rw [raw_covariance_spectral]
  simp only [modalVariance, pow_two]

theorem iid_variance_spectral (B : SpectralBasis A K) (f : A → ℝ) :
    iidCovariance B f f = baseVariance (coefficient B f) := by
  rw [iid_covariance_spectral]
  simp only [baseVariance, pow_two]

theorem coefficient_mode (B : SpectralBasis A K) (k l : K) :
    coefficient B (B.phi k) l = if k = l then 1 else 0 :=
  B.orthonormal k l

/-- Every spectral endpoint is realized by an actual residue scoring direction. -/
theorem mode_variances (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (k : K) :
    iidCovariance B (B.phi k) (B.phi k) = 1 ∧
    rawCovariance B rate w d (B.phi k) (B.phi k) = factor w d (rate k) := by
  classical
  rw [iid_variance_spectral, raw_variance_spectral]
  simp [baseVariance, modalVariance, coefficient_mode]

/-- A common covariance multiplier for every scoring direction exists precisely
when every spectral mode has that multiplier. This concerns all directions. -/
theorem scalar_at_iff (B : SpectralBasis A K) (rate : K → ℝ)
    (w : I → ℝ) (d : I → I → ℝ) (γ : ℝ) :
    (∀ f : A → ℝ, rawCovariance B rate w d f f = γ * iidCovariance B f f) ↔
      ∀ k, factor w d (rate k) = γ := by
  constructor
  · intro h k
    have hm := mode_variances B rate w d k
    simpa only [hm.1, hm.2, mul_one] using h (B.phi k)
  · intro h f
    rw [raw_variance_spectral, iid_variance_spectral]
    unfold modalVariance baseVariance
    simp_rw [h]
    rw [← Finset.sum_mul]
    ring

/-- Exact criterion for a specified finite scoring family. In contrast to the
all-direction result, this condition can hold in models with multiple rates. -/
theorem fixed_rows_iff {R : Type*} [Nonempty R] (F : K → ℝ) (c : R → K → ℝ)
    (hpos : ∀ a, 0 < baseVariance (c a)) :
    (∃ γ : ℝ, ∀ a, modalVariance F (c a) = γ * baseVariance (c a)) ↔
    (∀ a b, modalVariance F (c a) * baseVariance (c b) =
      modalVariance F (c b) * baseVariance (c a)) := by
  constructor
  · rintro ⟨γ, h⟩ a b
    rw [h a, h b]
    ring
  · intro h
    let a₀ : R := Classical.choice (inferInstance : Nonempty R)
    refine ⟨modalVariance F (c a₀) / baseVariance (c a₀), ?_⟩
    intro a
    have hz : baseVariance (c a₀) ≠ 0 := ne_of_gt (hpos a₀)
    apply (mul_right_cancel₀ hz)
    calc
      _ = modalVariance F (c a₀) * baseVariance (c a) := h a a₀
      _ = _ := by field_simp

end
end WeightedMaxZ
