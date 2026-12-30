module

public import GraphPruning.Births

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

open Filter Topology

theorem countable_tilt {G : Type*} (ν keep site : G → ℝ)
    (hsite : ∀ g, 0 ≤ site g ∧ site g ≤ keep g) (a : ℝ) :
    (∑' g : G, (ν g * keep g / a) * (site g / keep g)) = (∑' g, ν g * site g) / a := by
  rw [← tsum_div_const]
  apply tsum_congr
  intro g
  by_cases h : keep g = 0
  · have hs := hsite g
    have hz : site g = 0 := by rw [h] at hs; exact le_antisymm hs.2 hs.1
    simp [hz]
  · by_cases ha : a = 0
    · simp [ha]
    · field_simp

theorem waiting_time (a : ℝ) (ha : 0 < a) (hm : a ≤ 1) :
    HasSum (fun j : ℕ => (1-a)^j) (1/a) := by
  simpa using hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1-a) (by linarith)

theorem overflow_limit (n : ℕ) (q z : ℝ) (hq : 0 ≤ q) (hm : q ≤ 1)
    (hz : 1 < z) (hr : (1-q)*z < 1) :
    Tendsto (fun K : ℕ => ∑' b : Fin n → ℕ,
      if K ≤ ∑ i, b i then ∏ i, yuleBirthMass q (b i) else 0) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (q / (1-(1-q)*z))^n/z^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hz)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro k
    apply tsum_nonneg
    intro b
    split
    · apply prod_nonneg
      intro i _
      exact mul_nonneg hq (pow_nonneg (sub_nonneg.mpr hm) _)
    · exact le_rfl
  · exact fun k => yule_overflow n k q z hq hm hz hr

theorem admissible_radius (q : ℝ) (h : 0 < q) :
    1 < 1 + q/2 ∧ (1-q) * (1+q/2) < 1 := by
  constructor <;> nlinarith

end GraphPruning.Proof
