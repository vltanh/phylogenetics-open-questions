module
public import Furnas.Defs
public noncomputable section
namespace Furnas
open Filter Topology MeasureTheory
open scoped BigOperators

theorem finiteMoments (M : Model) (n k : ℕ) (hn : 2≤n) (hk : k=1 ∨ k=2) : m M n k = ∑ i ∈ Finset.Icc 1 (n/2), split M n i*block M n i k := by
  sorry

theorem singleton (M : Model) : m M 1 1=1 ∧ m M 1 2=1 := by
  sorry

theorem enumerationConstants : ∃ ρ c : ℝ, Constants ρ c := by
  sorry

theorem yuleCDF (ρ c : ℝ) (hc : Constants ρ c) (x : ℝ) : Tendsto (fun n => dcdf n x) atTop (𝓝 (if x<0 then 0 else x/Real.sqrt (x^2+16*c^2))) := by
  sorry

theorem yuleMean (ρ c : ℝ) (hc : Constants ρ c) : Tendsto (fun n : ℕ => Real.sqrt n*(1-fmean .yule n)) atTop (𝓝 (4*c)) := by
  sorry

theorem yuleVariance (ρ c : ℝ) (hc : Constants ρ c) : Tendsto (fun n : ℕ => n*fvar .yule n/Real.log n) atTop (𝓝 (8*c^2)) := by
  sorry

theorem pdaLimit (ρ c : ℝ) (hc : Constants ρ c) : ∃! μ : Measure ℝ, fixed ρ μ := by
  sorry

theorem pdaConvergence (ρ c : ℝ) (hc : Constants ρ c) (μ : Measure ℝ) (hμ : fixed ρ μ) (f : ℝ → ℝ) (hf : Continuous f) : Tendsto (fun n => average .uniform n (fun t => f (fractional t))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  sorry

theorem pdaType (ρ c : ℝ) (hc : Constants ρ c) (μ : Measure ℝ) (hμ : fixed ρ μ) : (∀ x : ℝ, μ {x}=0) ∧ (∀ a b : ℝ, 0≤a → a<b → b≤1 → 0<μ (Set.Ioo a b)) ∧ ∃ E : Set ℝ, MeasurableSet E ∧ volume E=0 ∧ μ E=1 := by
  sorry

theorem pdaMoments (ρ c : ℝ) (hc : Constants ρ c) : 0<center ρ ∧ 0<spread ρ ∧ Tendsto (fmean .uniform) atTop (𝓝 (center ρ)) ∧ Tendsto (fvar .uniform) atTop (𝓝 (spread ρ)) := by
  sorry

end Furnas
