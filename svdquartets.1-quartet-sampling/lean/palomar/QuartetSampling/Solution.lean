import QuartetSampling.Budget

namespace QuartetSamplingChallenge
open QuartetSampling

theorem gadget_binary_hierarchy {k : ℕ} (hk : 1 ≤ k) (cfg : Configuration k) :
    BinaryHierarchy (hierarchy cfg) := by
  exact QuartetSampling.gadget_binary_hierarchy hk cfg

theorem all_quartets_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (fun cfg : Configuration k =>
      fun q : Query k => Observation cfg q.val) := by
  exact QuartetSampling.all_quartets_injective hk

theorem quartet_sampling_lower_bound {k m : ℕ} (hk : 2 ≤ k)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let μ : ℝ := (k : ℝ) * (1-p)^m
    (2:ℝ)/3 * μ/(1+μ) ≤ averageError dec := by
  exact QuartetSampling.quartet_sampling_lower_bound hk dec hd

theorem fixed_target_lower_bound {k m : ℕ} (hk : 2 ≤ k)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let μ : ℝ := (k : ℝ) * (1-p)^m
    ∃ cfg : Configuration k, (2:ℝ)/3 * μ/(1+μ) ≤ fixedError dec cfg := by
  exact QuartetSampling.fixed_target_lower_bound hk dec hd

theorem necessary_quartet_budget {k m : ℕ} (hk : 2 ≤ k) (δ : ℝ)
    (hδ : δ < (2:ℝ)/3)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) (hsuccess : averageError dec ≤ δ) :
    (k : ℝ) * (1 - ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ))^m ≤
      3*δ/(2-3*δ) := by
  exact QuartetSampling.necessary_quartet_budget hk δ hδ dec hd hsuccess

theorem necessary_logarithmic_budget {k m : ℕ} (hk : 2 ≤ k)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < (2:ℝ)/3)
    (dec : (Fin m → Query k) → SampleData k m → Configuration k → ℝ)
    (hd : ∀ s, Decoder (dec s)) (hsuccess : averageError dec ≤ δ) :
    let p : ℝ := ((3*k-3 : ℕ) : ℝ) / ((3*k).choose 4 : ℝ)
    let C : ℝ := 3*δ/(2-3*δ)
    Real.log ((k:ℝ)/C) / (-Real.log (1-p)) ≤ (m:ℝ) ∧
    Real.log ((k:ℝ)/C) / (2*p) ≤ (m:ℝ) := by
  exact QuartetSampling.necessary_logarithmic_budget hk δ hδ0 hδ dec hd hsuccess

end QuartetSamplingChallenge
