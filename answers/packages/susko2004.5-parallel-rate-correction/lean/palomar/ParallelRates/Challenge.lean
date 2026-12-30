import ParallelRates.Defs

open scoped BigOperators
open Classical

noncomputable section

namespace ParallelRates

theorem quartet_fourier_gap {Ω : Type*} [Fintype Ω]
    (p F t : Ω → ℝ) (h : 0 < weightedAverage p (fun w => (1 - t w) * F w)) :
    weightedAverage p (fun w => t w * F w) < weightedAverage p F := by
  sorry

theorem independent_center_ratio {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (p F : Ω → ℝ) (q t : Ω' → ℝ) (hnorm : ∑ w, q w = 1)
    (hfull : weightedAverage p F ≠ 0) :
    (∑ w, ∑ v, p w * q v * F w * t v) /
      (∑ w, ∑ v, p w * q v * F w) = weightedAverage q t := by
  sorry

theorem block_complement_ratio {V : Type*} [DecidableEq V]
    (S : Finset V) (μ : V → ℝ) (B : Finset (V × V)) (r : V × V → ℝ)
    (hμ : ∀ i ∈ S, μ i ≠ 0) (hr : ∀ e ∈ B, r e ≠ 0)
    (hvalid : ∀ e ∈ B, e.1 ≠ e.2) {i j : V}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    complementRatio S (fun X => blockMoment X μ B r) i j =
      ∏ e ∈ B.filter (joins i j), r e := by
  sorry

theorem terminal_mean_from_complements {V : Type*} [DecidableEq V]
    (S : Finset V) (μ : V → ℝ) (B : Finset (V × V)) (r : V × V → ℝ)
    (hμ : ∀ i ∈ S, μ i ≠ 0) (hr : ∀ e ∈ B, r e ≠ 0)
    {i : V} (hi : i ∈ S) :
    blockMoment S μ B r / blockMoment (S.erase i) μ B r =
      μ i * ∏ e ∈ B.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S ∧ (e.1 = i ∨ e.2 = i)), r e := by
  sorry

theorem corrected_path_additive {E : Type*} (path : Finset E)
    (f : E → ℝ) {κ c : ℝ} (hκ : 0 < κ) (hf : ∀ e ∈ path, 0 < f e)
    (h : c = κ * ∏ e ∈ path, f e) :
    jcDistance (c/κ) = ∑ e ∈ path, jcDistance (f e) := by
  sorry

theorem source_two_rate_covariance (π π₀₀ u : ℝ) :
    (π₀₀ + 2*(π - π₀₀)*u + (1 - 2*π + π₀₀)*u^2) -
       (π + (1 - π)*u)^2 = (1-u)^2 * (π₀₀ - π^2) := by
  sorry

theorem corrected_quartet_orders {F θ K : ℝ} (hF : 0 < F)
    (ht : 0 < θ ∧ θ < 1) (hK : 1 < K*θ^2) :
    F < K*θ^2*F ∧ (K*θ^2*F)/K < F := by
  sorry

end ParallelRates
