module

public import RateThreshold.EventDefs

@[expose] public section
namespace RateThreshold
open Finset Filter
open scoped Topology

theorem zero_column :
    witnessQ 0 1 2 3 = 0 ∧
    ∀ i, five (witnessFive i) = (![1/4,1/2,1/4,1/2,1/4,1/4] : Fin 6 → ℝ) i := by
  constructor
  · norm_num [witnessQ, indicator, columnA, columnB]
  intro i
  fin_cases i <;> norm_num [five, witnessFive, triples, witnessQ, indicator, columnA, columnB]

theorem zero_extension {A : (Fin 6 → ℝ) → ℝ} (h : Internal A) :
    witnessQ 0 1 2 3 = 0 ∧ 1/4 ≤ extendPair A witnessFive := by
  refine ⟨zero_column.1, le_max_of_le_right (h _ (1/4) (1/2) ?_).1⟩
  intro i
  rw [zero_column.2]
  fin_cases i <;> norm_num [Set.mem_Icc]

theorem mean_attained (R : Fin 4 → Fin 3 → ℝ) :
    (∃ f, columnMean R f = quartetMean R) ∧ (∀ f, quartetMean R ≤ columnMean R f) := by
  constructor
  · choose f _ hf using fun i => exists_mem_eq_inf' univ_nonempty (R i)
    exact ⟨f,by simp only [quartetMean, columnMean,hf]⟩
  intro f
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => inf'_le _ (mem_univ (f i)))) (by norm_num)

theorem sign_test (R : Fin 4 → Fin 3 → ℝ) (P U V : ℝ) :
    (U < quartetMean R / 3 ∧ V < quartetMean R / 3 ∧ quartetMean R / 3 ≤ P) ↔
    ((∀ f, 3*U < columnMean R f ∧ 3*V < columnMean R f) ∧
      ∃ f, columnMean R f ≤ 3*P) := by
  obtain ⟨⟨g,hg⟩,h⟩ := mean_attained R
  constructor
  · rintro ⟨a,b,d⟩
    exact ⟨fun f => ⟨by linarith [h f],by linarith [h f]⟩,g,by linarith⟩
  rintro ⟨a,f,d⟩
  exact ⟨by linarith [(a g).1],by linarith [(a g).2],by linarith [h f]⟩

theorem quartet_unique (P U D : ℝ → ℝ) (c K : ℝ) (k : 0 < K)
    (p : Tendsto P atTop (𝓝 K)) (u : Tendsto U atTop (𝓝 K))
    (d : Tendsto D atTop (𝓝 (3*K))) (good : ∀ r : ℝ, 0 < r → U r < c*D r ∧ c*D r ≤ P r) :
    c = 1/3 := by
  have t := tendsto_const_nhds (x := c) |>.mul d
  have h := le_of_tendsto_of_tendsto u t ((eventually_gt_atTop (0:ℝ)).mono
    (fun r hr => (good r hr).1.le))
  have e := le_of_tendsto_of_tendsto t p ((eventually_gt_atTop (0:ℝ)).mono
    (fun r hr => (good r hr).2))
  apply mul_right_cancel₀ k.ne'
  linarith

end RateThreshold
