module

public import GaussianBoundary.Scalar

@[expose] public section

noncomputable section
open scoped Topology BigOperators Matrix MatrixOrder
open Matrix

namespace GaussianBoundary

variable {I : Type*} [finiteI : Fintype I] [decI : DecidableEq I]

theorem stein_spectral {A : Matrix I I ℝ} (hA : A.PosDef) :
    steinGap A = ∑ i, scalarGap (hA.isHermitian.eigenvalues i) := by
  rw [steinGap, hA.isHermitian.trace_eq_sum_eigenvalues,
    hA.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]
  simp [scalarGap, Finset.sum_sub_distrib]

theorem stein_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) : 0 ≤ steinGap A := by
  rw [stein_spectral hA]
  exact Finset.sum_nonneg (fun i _ => scalar_gap_nonneg (hA.eigenvalues_pos i))

theorem eigenvalue_gap_le {A : Matrix I I ℝ} (hA : A.PosDef) (i : I) :
    scalarGap (hA.isHermitian.eigenvalues i) ≤ steinGap A := by
  rw [stein_spectral hA]
  exact Finset.single_le_sum (fun j _ => scalar_gap_nonneg (hA.eigenvalues_pos j))
    (Finset.mem_univ i)

theorem sqrt_positive {S : Matrix I I ℝ} (hS : S.PosDef) : (CFC.sqrt S).PosDef := by
  exact (CFC.sqrt_nonneg S).posSemidef.posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff S hS.posSemidef.nonneg).mpr hS.isUnit)

theorem whitened_positive {S C : Matrix I I ℝ} (hS : S.PosDef) (hC : C.PosDef) :
    (whitenedPrecision S C).PosDef := by
  have hw := sqrt_positive hS
  simpa only [hw.isHermitian.eq, whitenedPrecision] using
    hC.inv.conjTranspose_mul_mul_same hw.mulVec_injective

theorem whitened_trace {S C : Matrix I I ℝ} (hS : S.PosDef) :
    (whitenedPrecision S C).trace = (S * C⁻¹).trace := by
  rw [whitenedPrecision, Matrix.trace_mul_cycle, ← sq,
    CFC.sq_sqrt S hS.posSemidef.nonneg]

theorem whitened_det {S C : Matrix I I ℝ} (hS : S.PosDef) :
    (whitenedPrecision S C).det = S.det / C.det := by
  have hw : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, ← sq, CFC.sq_sqrt S hS.posSemidef.nonneg]
  simp only [whitenedPrecision, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv]
  rw [div_eq_mul_inv]
  calc
    (CFC.sqrt S).det * C.det⁻¹ * (CFC.sqrt S).det =
        ((CFC.sqrt S).det * (CFC.sqrt S).det) * C.det⁻¹ := by ring
    _ = S.det * C.det⁻¹ := by rw [hw]

theorem quadratic_nonneg {A : Matrix I I ℝ} (hA : A.PosSemidef) (v : I → ℝ) :
    0 ≤ quadratic A v := by
  simpa [quadratic] using hA.dotProduct_mulVec_nonneg v

theorem excess_decomposition {S C : Matrix I I ℝ} (hS : S.PosDef) (hC : C.PosDef)
    (m u : I → ℝ) :
    gaussianExcess S m C u = steinGap (whitenedPrecision S C) +
      quadratic C⁻¹ (m - u) := by
  have hd : Real.log (whitenedPrecision S C).det = Real.log S.det - Real.log C.det := by
    rw [whitened_det hS]
    exact Real.log_div hS.det_pos.ne' hC.det_pos.ne'
  unfold gaussianExcess gaussianLoss steinGap
  rw [whitened_trace hS, hd]
  ring

theorem gaussian_excess_nonneg {S C : Matrix I I ℝ} (hS : S.PosDef) (hC : C.PosDef)
    (m u : I → ℝ) : 0 ≤ gaussianExcess S m C u := by
  rw [excess_decomposition hS hC]
  exact add_nonneg (stein_nonneg (whitened_positive hS hC))
    (quadratic_nonneg hC.inv.posSemidef _)

/-- Arbitrarily accurate global approximate minima exist in every nonempty feasible family. -/
theorem approximate_minimum_exists {S : Matrix I I ℝ} (hS : S.PosDef) (m : I → ℝ)
    (family : Set (Matrix I I ℝ × (I → ℝ))) (hne : family.Nonempty)
    (hpd : ∀ θ ∈ family, θ.1.PosDef) {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ family, ∀ θ₀ ∈ family,
      gaussianLoss S m θ.1 θ.2 ≤ gaussianLoss S m θ₀.1 θ₀.2 + η := by
  let values := (fun θ : Matrix I I ℝ × (I → ℝ) => gaussianLoss S m θ.1 θ.2) '' family
  have hb : BddBelow values := by
    refine ⟨Real.log S.det + Fintype.card I, ?_⟩
    rintro y ⟨θ, hθ, rfl⟩
    have hh := gaussian_excess_nonneg hS (hpd θ hθ) m θ.2
    dsimp [gaussianExcess] at hh
    linarith
  obtain ⟨y, ⟨θ, hθ, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hne.image _)
    (lt_add_of_pos_right (sInf values) hη)
  refine ⟨θ, hθ, fun θ₀ hθ₀ => ?_⟩
  have hh : sInf values ≤ gaussianLoss S m θ₀.1 θ₀.2 :=
    csInf_le hb ⟨θ₀, hθ₀, rfl⟩
  linarith

/-- A candidate comparison supplies a spectral and mean certificate on the full SPD domain. -/
theorem likelihood_certificate {S C C₀ : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) (hC₀ : C₀.PosDef)
    (m u u₀ : I → ℝ) {η : ℝ}
    (hfit : gaussianLoss S m C u ≤ gaussianLoss S m C₀ u₀ + η) :
    steinGap (whitenedPrecision S C) ≤ gaussianExcess S m C₀ u₀ + η ∧
    quadratic C⁻¹ (m - u) ≤ gaussianExcess S m C₀ u₀ + η := by
  have he : gaussianExcess S m C u ≤ gaussianExcess S m C₀ u₀ + η := by
    dsimp [gaussianExcess]
    linarith
  rw [excess_decomposition hS hC] at he
  have hq := quadratic_nonneg hC.inv.posSemidef (m - u)
  have hb := stein_nonneg (whitened_positive hS hC)
  constructor <;> linarith

theorem likelihood_eigenvalue_certificate {S C C₀ : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) (hC₀ : C₀.PosDef)
    (m u u₀ : I → ℝ) {η : ℝ}
    (hfit : gaussianLoss S m C u ≤ gaussianLoss S m C₀ u₀ + η) (i : I) :
    |(whitened_positive hS hC).isHermitian.eigenvalues i - 1| ≤
      spectralRadiusBound (gaussianExcess S m C₀ u₀ + η) := by
  apply eigenvalue_deviation ((whitened_positive hS hC).eigenvalues_pos i)
  exact (eigenvalue_gap_le (whitened_positive hS hC) i).trans
    (likelihood_certificate hS hC hC₀ m u u₀ hfit).1

theorem likelihood_eigenvalue_sublevel {S C C₀ : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) (hC₀ : C₀.PosDef)
    (m u u₀ : I → ℝ) {η : ℝ}
    (hfit : gaussianLoss S m C u ≤ gaussianLoss S m C₀ u₀ + η) (i : I) :
    Real.exp (-(gaussianExcess S m C₀ u₀ + η) - 1) ≤
      (whitened_positive hS hC).isHermitian.eigenvalues i ∧
    (whitened_positive hS hC).isHermitian.eigenvalues i ≤
      2 * (gaussianExcess S m C₀ u₀ + η + Real.log 2) := by
  apply scalar_sublevel_bounds ((whitened_positive hS hC).eigenvalues_pos i)
  exact (eigenvalue_gap_le (whitened_positive hS hC) i).trans
    (likelihood_certificate hS hC hC₀ m u u₀ hfit).1

/-- Entrywise spectral control with a dimension factor; no coordinate bounds are assumed. -/
theorem spectral_entry_bound {A : Matrix I I ℝ} (hA : A.PosDef) {r : ℝ}
    (hr : 0 ≤ r) (hev : ∀ k, |hA.isHermitian.eigenvalues k - 1| ≤ r) (i j : I) :
    |A i j - (1 : Matrix I I ℝ) i j| ≤ Fintype.card I * r := by
  let U := hA.isHermitian.eigenvectorUnitary
  have hs := hA.isHermitian.spectral_theorem
  change A = (U : Matrix I I ℝ) * Matrix.diagonal hA.isHermitian.eigenvalues *
    (star U : Matrix I I ℝ) at hs
  have hrep : A - 1 = (U : Matrix I I ℝ) *
      Matrix.diagonal (fun k => hA.isHermitian.eigenvalues k - 1) *
      (star U : Matrix I I ℝ) := by
    rw [← Matrix.diagonal_sub, Matrix.diagonal_one, mul_sub, sub_mul,
      mul_one, Unitary.mul_star_self_of_mem U.property, ← hs]
  have hu (k l : I) : |(U : Matrix I I ℝ) k l| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using entry_norm_bound_of_unitary U.property k l
  change |(A - 1) i j| ≤ _
  rw [hrep, Matrix.mul_apply]
  calc
    |∑ k, ((U : Matrix I I ℝ) * Matrix.diagonal
        (fun k => hA.isHermitian.eigenvalues k - 1)) i k * (star U : Matrix I I ℝ) k j|
        ≤ ∑ k, |((U : Matrix I I ℝ) * Matrix.diagonal
          (fun k => hA.isHermitian.eigenvalues k - 1)) i k * (star U : Matrix I I ℝ) k j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : I, r := by
      apply Finset.sum_le_sum
      intro k _
      change |((U : Matrix I I ℝ) * Matrix.diagonal
        (fun k => hA.isHermitian.eigenvalues k - 1)) i k *
        star ((U : Matrix I I ℝ) j k)| ≤ r
      rw [Matrix.mul_diagonal]
      simp only [star_trivial, abs_mul]
      have hp : |(U : Matrix I I ℝ) i k| * |hA.isHermitian.eigenvalues k - 1| ≤ r := by
        simpa using mul_le_mul (hu i k) (hev k) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa using mul_le_mul hp (hu j k) (abs_nonneg _) hr
    _ = Fintype.card I * r := by simp

theorem likelihood_entry_certificate {S C C₀ : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) (hC₀ : C₀.PosDef)
    (m u u₀ : I → ℝ) {η : ℝ}
    (hfit : gaussianLoss S m C u ≤ gaussianLoss S m C₀ u₀ + η) (i j : I) :
    |whitenedPrecision S C i j - (1 : Matrix I I ℝ) i j| ≤
      Fintype.card I * spectralRadiusBound (gaussianExcess S m C₀ u₀ + η) := by
  apply spectral_entry_bound (whitened_positive hS hC)
  · unfold spectralRadiusBound
    positivity
  · exact likelihood_eigenvalue_certificate hS hC hC₀ m u u₀ hfit

theorem covariance_reconstruction {S C : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) :
    CFC.sqrt S * (whitenedPrecision S C)⁻¹ * CFC.sqrt S = C := by
  have hw := isUnit_iff_ne_zero.mpr (sqrt_positive hS).det_pos.ne'
  have hc := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  rw [whitenedPrecision, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hc]
  calc
    CFC.sqrt S * ((CFC.sqrt S)⁻¹ * (C * (CFC.sqrt S)⁻¹)) * CFC.sqrt S =
        (CFC.sqrt S * (CFC.sqrt S)⁻¹) * C * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) := by
      simp only [mul_assoc]
    _ = C := by
      rw [Matrix.mul_nonsing_inv _ hw, Matrix.nonsing_inv_mul _ hw]
      simp

theorem mean_coordinate_bound {C : Matrix I I ℝ} (hC : C.PosDef) (v : I → ℝ) (i : I) :
    (v i) ^ 2 ≤ C i i * quadratic C⁻¹ v := by
  have hh := hC.star_dotProduct_mulVec_mul_le (Pi.single i 1) (C⁻¹ *ᵥ v)
  have hc := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have hcancel : C *ᵥ (C⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hc, Matrix.one_mulVec]
  have hq : (C⁻¹ *ᵥ v) ⬝ᵥ v = quadratic C⁻¹ v := by
    exact dotProduct_comm _ _
  simpa [hcancel, quadratic, dotProduct_comm, pow_two] using hh

end GaussianBoundary
