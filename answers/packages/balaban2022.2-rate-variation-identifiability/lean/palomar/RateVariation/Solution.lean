module

public import RateVariation.Main

@[expose] public section

noncomputable section

namespace RateVariationChallenge
open RateVariation Set

theorem recover_summarize (f : Counts) : recover (summarize f) = f := by
  exact @RateVariation.recover_summarize f

theorem summarize_recover (s : Summary) : summarize (recover s) = s := by
  exact @RateVariation.summarize_recover s

theorem joint_symmetric (ω : ℝ) (f : Counts) : (joint ω f).transpose = joint ω f := by
  exact @RateVariation.joint_symmetric ω f

theorem joint_row_sums (ω : ℝ) (f : Counts) :
    (∀ i : Fin 4, ∑ j : Fin 4, joint ω f i j =
      if i = 0 ∨ i = 1 then ω / 2 else (1 - ω) / 2) := by
  exact @RateVariation.joint_row_sums ω f

theorem tk4_block_trace (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.oddDiag₁ + q.oddDiag₂ ω = q.evenDecay ω + 4 * q.z := by
  exact @RateVariation.tk4_block_trace q ω hω

theorem tk4_block_difference (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.oddDiag₂ ω - q.oddDiag₁ = (2 * ω - 1) * q.evenDecay ω := by
  exact @RateVariation.tk4_block_difference q ω hω

theorem tk4_mean_distance (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.meanDistance ω =
      (q.oddDiag₁ + q.oddDiag₂ ω +
        (8 * ω * (1 - ω) - 1) * q.evenDecay ω) / 4 := by
  exact @RateVariation.tk4_mean_distance q ω hω

theorem tk4_stationary_mean (q : Rates) {ω : ℝ} (hω : ω ≠ 1) :
    q.meanDistance ω = 2 * ω * (q.x + q.y) + q.z := by
  exact @RateVariation.tk4_stationary_mean q ω hω

theorem inverseOdd_difference {«λ₁» «λ₂» x₁ x₂ m₁ m₂ : ℝ}
    (hEigen : «λ₁» ≠ «λ₂») :
    inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₂ - inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₁ =
      (x₂ - x₁) * (m₁ - m₂) / («λ₁» - «λ₂») := by
  exact @RateVariation.inverseOdd_difference «λ₁» «λ₂» x₁ x₂ m₁ m₂ hEigen

theorem inverseOdd_trace {«λ₁» «λ₂» x₁ x₂ m₁ m₂ : ℝ}
    (hEigen : «λ₁» ≠ «λ₂») (htrace : m₁ + m₂ = «λ₁» + «λ₂») :
    inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₁ + inverseOddDiag «λ₁» «λ₂» x₁ x₂ m₂ = x₁ + x₂ := by
  exact @RateVariation.inverseOdd_trace «λ₁» «λ₂» x₁ x₂ m₁ m₂ hEigen htrace

theorem gammaInverse_forward {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    gammaInverse α (gammaForward α x) = x := by
  exact @RateVariation.gammaInverse_forward α x hα hx

theorem gammaForward_inverse {α «λ» : ℝ} (hα : 0 < α) (hEigen : 0 < «λ») :
    gammaForward α (gammaInverse α «λ») = «λ» := by
  exact @RateVariation.gammaForward_inverse α «λ» hα hEigen

theorem gammaForward_bounds {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    0 < gammaForward α x ∧ gammaForward α x < 1 := by
  exact @RateVariation.gammaForward_bounds α x hα hx

theorem gammaForward_strictAnti {α x y : ℝ} (hα : 0 < α)
    (hx : 0 ≤ x) (hxy : x < y) : gammaForward α y < gammaForward α x := by
  exact @RateVariation.gammaForward_strictAnti α x y hα hx hxy

theorem gammaInverse_eq_decay (α «λ» : ℝ) :
    gammaInverse α «λ» = decay (-Real.log «λ») (1 / α) := by
  exact @RateVariation.gammaInverse_eq_decay α «λ»

theorem decay_forward {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    decay (-Real.log (gammaForward α x)) (1 / α) = x := by
  exact @RateVariation.decay_forward α x hα hx

theorem complementaryRate_nonneg_iff {a b c r : ℝ} (hr : 0 < r) :
    0 ≤ complementaryRate a b c r ↔ admissible a b c r := by
  exact @RateVariation.complementaryRate_nonneg_iff a b c r hr

theorem known_shape_distance (p : SpectralTK4) {α : ℝ} (hα : 0 < α)
    (h₀ : 0 ≤ p.x₀) (h₁ : 0 ≤ p.x₁) (h₂ : 0 ≤ p.x₂) :
    correctedDistance p.ω (-Real.log (gammaForward α p.x₁))
      (-Real.log (gammaForward α p.x₂)) (-Real.log (gammaForward α p.x₀)) (1 / α) =
      p.meanDistance := by
  exact @RateVariation.known_shape_distance p α hα h₀ h₁ h₂

theorem jc_joint_reconstruction («λ» : ℝ) : joint (1 / 2) (jcCounts «λ») = jcJoint «λ» := by
  exact @RateVariation.jc_joint_reconstruction «λ»

theorem jc_summary («λ» : ℝ) :
    summarize (jcCounts «λ») =
      ⟨5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8, 5 * (1 - «λ») / 8⟩ := by
  exact @RateVariation.jc_summary «λ»

theorem jc_same_observation {α «λ» : ℝ} (hα : 0 < α) (hEigen : 0 < «λ») :
    gammaForward α ((4 / 3 : ℝ) * jcDistance α «λ») = «λ» := by
  exact @RateVariation.jc_same_observation α «λ» hα hEigen

theorem entropySecant_equal_center {A B : ℝ} (hA : 1 < A) (hAB : A < B) :
    entropySecant 1 (A + B - 1) < entropySecant A B := by
  exact @RateVariation.entropySecant_equal_center A B hA hAB

theorem entropySecant_one_mono {C D : ℝ} (hC : 1 < C) (hCD : C ≤ D) :
    entropySecant 1 C ≤ entropySecant 1 D := by
  exact @RateVariation.entropySecant_one_mono C D hC hCD

theorem entropySecant_strict {A B C : ℝ} (hA : 1 < A) (hAB : A < B)
    (hC : 1 < C) (hbound : C ≤ A + B - 1) :
    entropySecant 1 C < entropySecant A B := by
  exact @RateVariation.entropySecant_strict A B C hA hAB hC hbound

theorem exp_sub_one_pos {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    0 < Real.exp (q * r) - 1 := by
  exact @RateVariation.exp_sub_one_pos q r hq hr

theorem expRatio_hasDerivAt {q c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (expRatio q c)
      ((q * Real.exp (q * r) * (Real.exp (c * r) - 1) -
        (Real.exp (q * r) - 1) * (c * Real.exp (c * r))) /
          (Real.exp (c * r) - 1) ^ 2) r := by
  exact @RateVariation.expRatio_hasDerivAt q c r hc hr

theorem expRatio_derivative_neg {q c r : ℝ}
    (hq : 0 < q) (hqc : q < c) (hr : 0 < r) :
    deriv (expRatio q c) r < 0 := by
  exact @RateVariation.expRatio_derivative_neg q c r hq hqc hr

theorem expRatio_strictAntiOn {q c : ℝ} (hq : 0 < q) (hqc : q < c) :
    StrictAntiOn (expRatio q c) (Ioi 0) := by
  exact @RateVariation.expRatio_strictAntiOn q c hq hqc

theorem admissible_iff_ratio_sum {a b c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    admissible a b c r ↔ 1 ≤ expRatio a c r + expRatio b c r := by
  exact @RateVariation.admissible_iff_ratio_sum a b c r hc hr

theorem admissible_downward {a b c r s : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : 0 < r) (hrs : r ≤ s) (hs : admissible a b c s) :
    admissible a b c r := by
  exact @RateVariation.admissible_downward a b c r s ha hab hc hr hrs hs

theorem shapeRatio_hasDerivAt {a b c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (shapeRatio a b c)
      (((b * Real.exp (b * r) - a * Real.exp (a * r)) *
          (Real.exp (c * r) - 1) -
        (Real.exp (b * r) - Real.exp (a * r)) * (c * Real.exp (c * r))) /
          (Real.exp (c * r) - 1) ^ 2) r := by
  exact @RateVariation.shapeRatio_hasDerivAt a b c r hc hr

theorem shapeRatio_derivative_pos {a b c r : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : admissible a b c r) :
    0 < deriv (shapeRatio a b c) r := by
  exact @RateVariation.shapeRatio_derivative_pos a b c r ha hab hc hr

theorem shapeRatio_strict {a b c r s : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) (hr : admissible a b c r) (hs : admissible a b c s)
    (hrs : r < s) : shapeRatio a b c r < shapeRatio a b c s := by
  exact @RateVariation.shapeRatio_strict a b c r s ha hab hc hr hs hrs

theorem fitsShape_unique {ω D Δ a b c r s : ℝ}
    (hω : 2 * ω - 1 ≠ 0) (hΔ : 0 < Δ)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hr : fitsShape ω D Δ a b c r) (hs : fitsShape ω D Δ a b c s) : r = s := by
  exact @RateVariation.fitsShape_unique ω D Δ a b c r s hω hΔ ha hab hc hr hs

theorem forward_inverse_exponential {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    Real.exp ((-Real.log (gammaForward α x)) * (1 / α)) = 1 + x / α := by
  exact @RateVariation.forward_inverse_exponential α x hα hx

theorem spectral_fits (p : SpectralTK4) {α : ℝ} (hα : 0 < α) (hp : p.valid) :
    fitsShape p.ω
      (p.direction * (gammaForward α p.x₁ - gammaForward α p.x₂))
      (gammaForward α p.x₁ - gammaForward α p.x₂)
      (-Real.log (gammaForward α p.x₁)) (-Real.log (gammaForward α p.x₂))
      (-Real.log (gammaForward α p.x₀)) (1 / α) := by
  exact @RateVariation.spectral_fits p α hα hp

theorem spectral_log_domain (p : SpectralTK4) {α : ℝ} (hα : 0 < α) (hp : p.valid) :
    0 < -Real.log (gammaForward α p.x₁) ∧
    -Real.log (gammaForward α p.x₁) < -Real.log (gammaForward α p.x₂) ∧
    0 < -Real.log (gammaForward α p.x₀) ∧
    0 < gammaForward α p.x₁ - gammaForward α p.x₂ := by
  exact @RateVariation.spectral_log_domain p α hα hp

theorem finite_shape_unique {ω D Δ a b c α β : ℝ}
    (hω : 2 * ω - 1 ≠ 0) (hΔ : 0 < Δ)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hα : fitsShape ω D Δ a b c (1 / α))
    (hβ : fitsShape ω D Δ a b c (1 / β)) : α = β := by
  exact @RateVariation.finite_shape_unique ω D Δ a b c α β hω hΔ ha hab hc hα hβ

theorem spectral_shape_unique (p : SpectralTK4) {α β : ℝ}
    (hα : 0 < α) (hp : p.valid) (hω : 2 * p.ω - 1 ≠ 0)
    (hβ : fitsShape p.ω
      (p.direction * (gammaForward α p.x₁ - gammaForward α p.x₂))
      (gammaForward α p.x₁ - gammaForward α p.x₂)
      (-Real.log (gammaForward α p.x₁)) (-Real.log (gammaForward α p.x₂))
      (-Real.log (gammaForward α p.x₀)) (1 / β)) : α = β := by
  exact @RateVariation.spectral_shape_unique p α β hα hp hω hβ

theorem balanced_exact_witness :
    jcDistance 1 (1 / 4) = 9 / 4 ∧ jcDistance 2 (1 / 4) = 3 / 2 ∧
    jcDistance 1 (1 / 4) ≠ jcDistance 2 (1 / 4) ∧
    gammaForward 1 ((4 / 3 : ℝ) * jcDistance 1 (1 / 4)) = 1 / 4 ∧
    gammaForward 2 ((4 / 3 : ℝ) * jcDistance 2 (1 / 4)) = 1 / 4 ∧
    summarize (jcCounts (1 / 4)) = ⟨15 / 32, 15 / 32, 15 / 32, 15 / 32⟩ := by
  exact @RateVariation.balanced_exact_witness

theorem boundary_same_observation {ω α «λ» : ℝ} (hω : ω ≠ 1)
    (hα : 0 < α) (hEigen : 0 < «λ») :
    (boundaryRates ω α «λ»).evenDecay ω = gammaInverse α «λ» ∧
    gammaForward α ((boundaryRates ω α «λ»).evenDecay ω) = «λ» ∧
    (boundaryRates ω α «λ»).meanDistance ω = boundaryDistance ω α «λ» := by
  exact @RateVariation.boundary_same_observation ω α «λ» hω hα hEigen

theorem boundary_fits_all {ω Δ c r : ℝ} (hr : 0 < r) :
    fitsShape ω ((2 * ω - 1) * Δ) Δ 0 c c r := by
  exact @RateVariation.boundary_fits_all ω Δ c r hr

theorem boundary_distance_witness {ω : ℝ} (hω : 0 < ω) (hω' : ω < 1) :
    boundaryDistance ω 1 (1 / 4) = 6 * ω * (1 - ω) ∧
    boundaryDistance ω 2 (1 / 4) = 4 * ω * (1 - ω) ∧
    boundaryDistance ω 1 (1 / 4) ≠ boundaryDistance ω 2 (1 / 4) := by
  exact @RateVariation.boundary_distance_witness ω hω hω'

end RateVariationChallenge
