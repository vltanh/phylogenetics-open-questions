import CriticalCensus.Core

namespace CriticalCensus

noncomputable section

open scoped BigOperators Topology

theorem censusMass_nonneg {q : ℕ} (b : ℕ) (M : Channel q)
    (hM : rowStochastic M) (n : ℕ) (i : Fin q) (c : Counts q) :
    0 ≤ censusMass b M n i c := by
  sorry

theorem censusMass_sum {q : ℕ} (b : ℕ) (M : Channel q)
    (hM : rowStochastic M) (n : ℕ) (i : Fin q) :
    (∑ c ∈ countGrid q (b ^ n), censusMass b M n i c) = 1 := by
  sorry

theorem erasure_extinction_masses (b n : ℕ) (p : ℝ) :
    (censusMass b (erasure p) n 0 (absorbingCounts (b ^ n)) = extinctionIterate b p n) ∧
    (censusMass b (erasure p) n 1 (absorbingCounts (b ^ n)) = 1) := by
  sorry

theorem erasure_tv (b n : ℕ) (p : ℝ) (_hb : 2 ≤ b) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    censusTV b (erasure p) n 0 1 = 1 - extinctionIterate b p n := by
  sorry

theorem erasure_survives (b : ℕ) (p : ℝ) (hb : 2 ≤ b) (hp : 0 < p) (hp₁ : p < 1)
    (hSuper : 1 < (b : ℝ) * p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ censusTV b (erasure p) n 0 1 := by
  sorry

theorem critical_extinction_bound (n : ℕ) : extinctionIterate 4 (1 / 2) n ≤ 1 / 4 := by
  sorry

theorem critical_erasure_tv_bound (n : ℕ) :
    (3 / 4 : ℝ) ≤ censusTV 4 (erasure (1 / 2)) n 0 1 := by
  sorry

theorem critical_erasure_survives (b : ℕ) (hb : 2 ≤ b) :
    let p := (Real.sqrt (b : ℝ))⁻¹
    (b : ℝ) * p ^ 2 = 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ censusTV b (erasure p) n 0 1 := by
  sorry

theorem erasure_tv_positive_limit (b : ℕ) (p : ℝ) (hb : 2 ≤ b)
    (hp : 0 < p) (hp₁ : p < 1) (hSuper : 1 < (b : ℝ) * p) :
    ∃ d : ℝ, 0 < d ∧ Filter.Tendsto (fun n => censusTV b (erasure p) n 0 1)
      Filter.atTop (𝓝 d) := by
  sorry

end
end CriticalCensus
