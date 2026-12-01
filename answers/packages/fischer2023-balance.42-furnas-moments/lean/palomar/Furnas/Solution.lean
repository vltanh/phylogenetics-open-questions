module
public import Furnas.Main
public noncomputable section
namespace FurnasChallenge
open Furnas Filter Topology
open scoped BigOperators

theorem finiteMoments (M : Model) (n k : ℕ) (hn : 2≤n) (hk : k=1 ∨ k=2) : m M n k = ∑ i ∈ Finset.Icc 1 (n/2), split M n i*block M n i k := by
  apply Furnas.finiteMoments <;> assumption

theorem singleton (M : Model) : m M 1 1=1 ∧ m M 1 2=1 := by
  apply Furnas.singleton <;> assumption

theorem enumerationConstants : ∃ ρ c : ℝ, Constants ρ c := by
  apply Furnas.enumerationConstants <;> assumption

theorem yuleCDF (ρ c : ℝ) (hc : Constants ρ c) (x : ℝ) : Tendsto (fun n => dcdf n x) atTop (𝓝 (if x<0 then 0 else x/Real.sqrt (x^2+16*c^2))) := by
  apply Furnas.yuleCDF <;> assumption

theorem yuleMean (ρ c : ℝ) (hc : Constants ρ c) : Tendsto (fun n : ℕ => Real.sqrt n*(1-fmean .yule n)) atTop (𝓝 (4*c)) := by
  apply Furnas.yuleMean <;> assumption

theorem yuleVariance (ρ c : ℝ) (hc : Constants ρ c) : Tendsto (fun n : ℕ => n*fvar .yule n/Real.log n) atTop (𝓝 (8*c^2)) := by
  apply Furnas.yuleVariance <;> assumption

theorem pdaLimit (ρ c : ℝ) (hc : Constants ρ c) : ∃! μ : Measure ℝ, fixed ρ μ := by
  apply Furnas.pdaLimit <;> assumption

theorem pdaConvergence (ρ c : ℝ) (hc : Constants ρ c) (μ : Measure ℝ) (hμ : fixed ρ μ) (f : ℝ → ℝ) (hf : Continuous f) : Tendsto (fun n => average .uniform n (fun t => f (fractional t))) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply Furnas.pdaConvergence <;> assumption

theorem pdaType (ρ c : ℝ) (hc : Constants ρ c) (μ : Measure ℝ) (hμ : fixed ρ μ) : (∀ x : ℝ, μ {x}=0) ∧ (∀ a b : ℝ, 0≤a → a<b → b≤1 → 0<μ (Set.Ioo a b)) ∧ ∃ E : Set ℝ, MeasurableSet E ∧ volume E=0 ∧ μ E=1 := by
  apply Furnas.pdaType <;> assumption

theorem pdaMoments (ρ c : ℝ) (hc : Constants ρ c) : 0<center ρ ∧ 0<spread ρ ∧ Tendsto (fmean .uniform) atTop (𝓝 (center ρ)) ∧ Tendsto (fvar .uniform) atTop (𝓝 (spread ρ)) := by
  apply Furnas.pdaMoments <;> assumption
end FurnasChallenge
