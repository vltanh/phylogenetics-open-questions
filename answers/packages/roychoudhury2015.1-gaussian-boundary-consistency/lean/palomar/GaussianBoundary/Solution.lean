module

public import GaussianBoundary.Main

@[expose] public section

noncomputable section
open scoped Topology BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open MeasureTheory Filter Matrix
namespace GaussianBoundaryChallenge
open GaussianBoundary
variable {I E : Type*} [finiteI : Fintype I] [decI : DecidableEq I] [finiteE : Fintype E]

theorem scalar_gap_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ scalarGap x := by
  exact GaussianBoundary.scalar_gap_nonneg hx

theorem scalar_gap_zero_iff {x : ℝ} (hx : 0 < x) : scalarGap x = 0 ↔ x = 1 := by
  exact GaussianBoundary.scalar_gap_zero_iff hx

theorem sqrt_gap {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x - 1) ^ 2 ≤ scalarGap x := by
  exact GaussianBoundary.sqrt_gap hx

theorem sqrt_deviation {x d : ℝ} (hx : 0 < x) (hd : scalarGap x ≤ d) :
    |Real.sqrt x - 1| ≤ Real.sqrt d := by
  exact GaussianBoundary.sqrt_deviation hx hd

theorem eigenvalue_deviation {x d : ℝ} (hx : 0 < x) (hd : scalarGap x ≤ d) :
    |x - 1| ≤ spectralRadiusBound d := by
  exact GaussianBoundary.eigenvalue_deviation hx hd

theorem eigenvalue_interval {x d : ℝ} (hx : 0 < x)
    (hd : scalarGap x ≤ d) (hd1 : d < 1) :
    (1 - Real.sqrt d) ^ 2 ≤ x ∧ x ≤ (1 + Real.sqrt d) ^ 2 := by
  exact GaussianBoundary.eigenvalue_interval hx hd hd1

theorem scalar_sublevel_bounds {x d : ℝ} (hx : 0 < x) (hd : scalarGap x ≤ d) :
    Real.exp (-d - 1) ≤ x ∧ x ≤ 2 * (d + Real.log 2) := by
  exact GaussianBoundary.scalar_sublevel_bounds hx hd

theorem spectral_bound_tendsto {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => spectralRadiusBound (d n)) atTop (𝓝 0) := by
  exact GaussianBoundary.spectral_bound_tendsto hd

theorem stein_spectral {A : Matrix I I ℝ} (hA : A.PosDef) :
    steinGap A = ∑ i, scalarGap (hA.isHermitian.eigenvalues i) := by
  exact GaussianBoundary.stein_spectral hA

theorem stein_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) : 0 ≤ steinGap A := by
  exact GaussianBoundary.stein_nonneg hA

theorem eigenvalue_gap_le {A : Matrix I I ℝ} (hA : A.PosDef) (i : I) :
    scalarGap (hA.isHermitian.eigenvalues i) ≤ steinGap A := by
  exact GaussianBoundary.eigenvalue_gap_le hA i

theorem sqrt_positive {S : Matrix I I ℝ} (hS : S.PosDef) : (CFC.sqrt S).PosDef := by
  exact GaussianBoundary.sqrt_positive hS

theorem whitened_positive {S C : Matrix I I ℝ} (hS : S.PosDef) (hC : C.PosDef) :
    (whitenedPrecision S C).PosDef := by
  exact GaussianBoundary.whitened_positive hS hC

theorem whitened_trace {S C : Matrix I I ℝ} (hS : S.PosDef) :
    (whitenedPrecision S C).trace = (S * C⁻¹).trace := by
  exact GaussianBoundary.whitened_trace hS

theorem whitened_det {S C : Matrix I I ℝ} (hS : S.PosDef) :
    (whitenedPrecision S C).det = S.det / C.det := by
  exact GaussianBoundary.whitened_det hS

theorem quadratic_nonneg {A : Matrix I I ℝ} (hA : A.PosSemidef) (v : I → ℝ) :
    0 ≤ quadratic A v := by
  exact GaussianBoundary.quadratic_nonneg hA v

theorem excess_decomposition {S C : Matrix I I ℝ} (hS : S.PosDef) (hC : C.PosDef)
    (m u : I → ℝ) :
    gaussianExcess S m C u = steinGap (whitenedPrecision S C) +
      quadratic C⁻¹ (m - u) := by
  exact GaussianBoundary.excess_decomposition hS hC m u

theorem gaussian_excess_nonneg {S C : Matrix I I ℝ} (hS : S.PosDef) (hC : C.PosDef)
    (m u : I → ℝ) : 0 ≤ gaussianExcess S m C u := by
  exact GaussianBoundary.gaussian_excess_nonneg hS hC m u

theorem approximate_minimum_exists {S : Matrix I I ℝ} (hS : S.PosDef) (m : I → ℝ)
    (family : Set (Matrix I I ℝ × (I → ℝ))) (hne : family.Nonempty)
    (hpd : ∀ θ ∈ family, θ.1.PosDef) {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ family, ∀ θ₀ ∈ family,
      gaussianLoss S m θ.1 θ.2 ≤ gaussianLoss S m θ₀.1 θ₀.2 + η := by
  exact GaussianBoundary.approximate_minimum_exists hS m family hne hpd hη

theorem likelihood_certificate {S C C₀ : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) (hC₀ : C₀.PosDef)
    (m u u₀ : I → ℝ) {η : ℝ}
    (hfit : gaussianLoss S m C u ≤ gaussianLoss S m C₀ u₀ + η) :
    steinGap (whitenedPrecision S C) ≤ gaussianExcess S m C₀ u₀ + η ∧
    quadratic C⁻¹ (m - u) ≤ gaussianExcess S m C₀ u₀ + η := by
  exact GaussianBoundary.likelihood_certificate hS hC hC₀ m u u₀ hfit

theorem likelihood_eigenvalue_certificate {S C C₀ : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) (hC₀ : C₀.PosDef)
    (m u u₀ : I → ℝ) {η : ℝ}
    (hfit : gaussianLoss S m C u ≤ gaussianLoss S m C₀ u₀ + η) (i : I) :
    |(whitened_positive hS hC).isHermitian.eigenvalues i - 1| ≤
      spectralRadiusBound (gaussianExcess S m C₀ u₀ + η) := by
  exact GaussianBoundary.likelihood_eigenvalue_certificate hS hC hC₀ m u u₀ hfit i

theorem likelihood_eigenvalue_sublevel {S C C₀ : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) (hC₀ : C₀.PosDef)
    (m u u₀ : I → ℝ) {η : ℝ}
    (hfit : gaussianLoss S m C u ≤ gaussianLoss S m C₀ u₀ + η) (i : I) :
    Real.exp (-(gaussianExcess S m C₀ u₀ + η) - 1) ≤
      (whitened_positive hS hC).isHermitian.eigenvalues i ∧
    (whitened_positive hS hC).isHermitian.eigenvalues i ≤
      2 * (gaussianExcess S m C₀ u₀ + η + Real.log 2) := by
  exact GaussianBoundary.likelihood_eigenvalue_sublevel hS hC hC₀ m u u₀ hfit i

theorem spectral_entry_bound {A : Matrix I I ℝ} (hA : A.PosDef) {r : ℝ}
    (hr : 0 ≤ r) (hev : ∀ k, |hA.isHermitian.eigenvalues k - 1| ≤ r) (i j : I) :
    |A i j - (1 : Matrix I I ℝ) i j| ≤ Fintype.card I * r := by
  exact GaussianBoundary.spectral_entry_bound hA hr hev i j

theorem likelihood_entry_certificate {S C C₀ : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) (hC₀ : C₀.PosDef)
    (m u u₀ : I → ℝ) {η : ℝ}
    (hfit : gaussianLoss S m C u ≤ gaussianLoss S m C₀ u₀ + η) (i j : I) :
    |whitenedPrecision S C i j - (1 : Matrix I I ℝ) i j| ≤
      Fintype.card I * spectralRadiusBound (gaussianExcess S m C₀ u₀ + η) := by
  exact GaussianBoundary.likelihood_entry_certificate hS hC hC₀ m u u₀ hfit i j

theorem covariance_reconstruction {S C : Matrix I I ℝ}
    (hS : S.PosDef) (hC : C.PosDef) :
    CFC.sqrt S * (whitenedPrecision S C)⁻¹ * CFC.sqrt S = C := by
  exact GaussianBoundary.covariance_reconstruction hS hC

theorem mean_coordinate_bound {C : Matrix I I ℝ} (hC : C.PosDef) (v : I → ℝ) (i : I) :
    (v i) ^ 2 ≤ C i i * quadratic C⁻¹ v := by
  exact GaussianBoundary.mean_coordinate_bound hC v i

theorem excess_at_truth_tendsto {S : ℕ → Matrix I I ℝ} {m : ℕ → I → ℝ}
    {C₀ : Matrix I I ℝ} (hC₀ : C₀.PosDef) (u₀ : I → ℝ)
    (hS : Tendsto S atTop (𝓝 C₀)) (hm : Tendsto m atTop (𝓝 u₀)) :
    Tendsto (fun n => gaussianExcess (S n) (m n) C₀ u₀) atTop (𝓝 0) := by
  exact GaussianBoundary.excess_at_truth_tendsto hC₀ u₀ hS hm

theorem inverse_tendsto {A : ℕ → Matrix I I ℝ} {A₀ : Matrix I I ℝ}
    (hA₀ : A₀.PosDef) (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun n => (A n)⁻¹) atTop (𝓝 A₀⁻¹) := by
  exact GaussianBoundary.inverse_tendsto hA₀ hA

theorem sqrt_tendsto {S : ℕ → Matrix I I ℝ} {S₀ : Matrix I I ℝ}
    (hS : ∀ n, (S n).PosDef) (hS₀ : S₀.PosDef) (hlim : Tendsto S atTop (𝓝 S₀)) :
    Tendsto (fun n => CFC.sqrt (S n)) atTop (𝓝 (CFC.sqrt S₀)) := by
  exact GaussianBoundary.sqrt_tendsto hS hS₀ hlim

theorem whitened_tendsto {S C : ℕ → Matrix I I ℝ} {m u : ℕ → I → ℝ}
    {C₀ : Matrix I I ℝ} (hS : ∀ n, (S n).PosDef) (hC : ∀ n, (C n).PosDef)
    (hC₀ : C₀.PosDef) (u₀ : I → ℝ) {η : ℕ → ℝ}
    (hfit : ∀ n, gaussianLoss (S n) (m n) (C n) (u n) ≤
      gaussianLoss (S n) (m n) C₀ u₀ + η n)
    (hd : Tendsto (fun n => gaussianExcess (S n) (m n) C₀ u₀ + η n) atTop (𝓝 0)) :
    Tendsto (fun n => whitenedPrecision (S n) (C n)) atTop (𝓝 1) := by
  exact GaussianBoundary.whitened_tendsto hS hC hC₀ u₀ hfit hd

theorem covariance_consistency {S C : ℕ → Matrix I I ℝ} {m u : ℕ → I → ℝ}
    {C₀ : Matrix I I ℝ} (hS : ∀ n, (S n).PosDef) (hC : ∀ n, (C n).PosDef)
    (hC₀ : C₀.PosDef) (u₀ : I → ℝ) {η : ℕ → ℝ}
    (hfit : ∀ n, gaussianLoss (S n) (m n) (C n) (u n) ≤
      gaussianLoss (S n) (m n) C₀ u₀ + η n)
    (hSlim : Tendsto S atTop (𝓝 C₀)) (hmlim : Tendsto m atTop (𝓝 u₀))
    (hη : Tendsto η atTop (𝓝 0)) : Tendsto C atTop (𝓝 C₀) := by
  exact GaussianBoundary.covariance_consistency hS hC hC₀ u₀ hfit hSlim hmlim hη

theorem mean_consistency {S C : ℕ → Matrix I I ℝ} {m u : ℕ → I → ℝ}
    {C₀ : Matrix I I ℝ} (hS : ∀ n, (S n).PosDef) (hC : ∀ n, (C n).PosDef)
    (hC₀ : C₀.PosDef) (u₀ : I → ℝ) {η : ℕ → ℝ}
    (hfit : ∀ n, gaussianLoss (S n) (m n) (C n) (u n) ≤
      gaussianLoss (S n) (m n) C₀ u₀ + η n)
    (hSlim : Tendsto S atTop (𝓝 C₀)) (hmlim : Tendsto m atTop (𝓝 u₀))
    (hη : Tendsto η atTop (𝓝 0)) : Tendsto u atTop (𝓝 u₀) := by
  exact GaussianBoundary.mean_consistency hS hC hC₀ u₀ hfit hSlim hmlim hη

theorem ae_moment_consistency {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (S C : Ω → ℕ → Matrix I I ℝ) (m u : Ω → ℕ → I → ℝ)
    {C₀ : Matrix I I ℝ} (hC₀ : C₀.PosDef) (u₀ : I → ℝ) (η : Ω → ℕ → ℝ)
    (hS : ∀ᵐ ω ∂P, ∀ n, (S ω n).PosDef) (hC : ∀ᵐ ω ∂P, ∀ n, (C ω n).PosDef)
    (hfit : ∀ᵐ ω ∂P, ∀ n, gaussianLoss (S ω n) (m ω n) (C ω n) (u ω n) ≤
      gaussianLoss (S ω n) (m ω n) C₀ u₀ + η ω n)
    (hSlim : ∀ᵐ ω ∂P, Tendsto (S ω) atTop (𝓝 C₀))
    (hmlim : ∀ᵐ ω ∂P, Tendsto (m ω) atTop (𝓝 u₀))
    (hη : ∀ᵐ ω ∂P, Tendsto (η ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (C ω) atTop (𝓝 C₀) ∧ Tendsto (u ω) atTop (𝓝 u₀) := by
  exact GaussianBoundary.ae_moment_consistency P S C m u hC₀ u₀ η hS hC hfit hSlim hmlim hη

theorem clade_covariance_psd (clade : E → I → ℝ) {weight : E → ℝ}
    (hw : nonnegativeWeights weight) : (cladeCovariance clade weight).PosSemidef := by
  exact GaussianBoundary.clade_covariance_psd clade hw

theorem clade_trace (clade : E → I → ℝ) (weight : E → ℝ) :
    (cladeCovariance clade weight).trace =
      ∑ e, weight e * (∑ i, clade e i ^ 2) := by
  exact GaussianBoundary.clade_trace clade weight

theorem weight_le_trace (clade : E → I → ℝ)
    (hne : ∀ e, ∃ i, clade e i = 1) {weight : E → ℝ}
    (hw : nonnegativeWeights weight) (e : E) :
    weight e ≤ (cladeCovariance clade weight).trace := by
  exact GaussianBoundary.weight_le_trace clade hne hw e

theorem clade_covariance_continuous (clade : E → I → ℝ) :
    Continuous (cladeCovariance clade : (E → ℝ) → Matrix I I ℝ) := by
  exact GaussianBoundary.clade_covariance_continuous clade

theorem clade_distance_identity (clade : E → I → ℝ) (weight : E → ℝ) (i j : I) :
    augmentedDistance (cladeCovariance clade weight) (some i) (some j) =
      ∑ e, weight e * (clade e i - clade e j) ^ 2 := by
  exact GaussianBoundary.clade_distance_identity clade weight i j

theorem covariance_from_augmented_distance (C : Matrix I I ℝ) (i j : I) :
    (augmentedDistance C none (some i) + augmentedDistance C none (some j) -
      augmentedDistance C (some i) (some j)) / 2 = C i j := by
  exact GaussianBoundary.covariance_from_augmented_distance C i j

theorem augmented_distance_tendsto {C : ℕ → Matrix I I ℝ} {C₀ : Matrix I I ℝ}
    (hC : Tendsto C atTop (𝓝 C₀)) :
    Tendsto (fun n => augmentedDistance (C n)) atTop (𝓝 (augmentedDistance C₀)) := by
  exact GaussianBoundary.augmented_distance_tendsto hC

theorem clade_cone_closed (clade : E → I → ℝ) (hne : ∀ e, ∃ i, clade e i = 1) :
    IsClosed {A : Matrix I I ℝ | ∃ weight, nonnegativeWeights weight ∧
      cladeCovariance clade weight = A} := by
  exact GaussianBoundary.clade_cone_closed clade hne

theorem finite_clade_family_closed {T : Type*} [Finite T]
    (clade : T → E → I → ℝ) (hne : ∀ t e, ∃ i, clade t e i = 1) :
    IsClosed (⋃ t, {A : Matrix I I ℝ | ∃ weight, nonnegativeWeights weight ∧
      cladeCovariance (clade t) weight = A}) := by
  exact GaussianBoundary.finite_clade_family_closed clade hne

theorem eventual_topology {T : Type*} [Finite T] [DecidableEq T]
    (cone : T → Set (Matrix I I ℝ)) (hclosed : ∀ t, IsClosed (cone t))
    (t₀ : T) {C₀ : Matrix I I ℝ} (hidentify : ∀ t, t ≠ t₀ → C₀ ∉ cone t)
    (fit : ℕ → T) (C : ℕ → Matrix I I ℝ) (hfit : ∀ n, C n ∈ cone (fit n))
    (hlim : Tendsto C atTop (𝓝 C₀)) : ∀ᶠ n in atTop, fit n = t₀ := by
  exact GaussianBoundary.eventual_topology cone hclosed t₀ hidentify fit C hfit hlim

end GaussianBoundaryChallenge
