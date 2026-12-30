module

public import NegativeComplexity.Main
public import NegativeComplexity.Information

@[expose] public section

namespace NegativeComplexity

open scoped BigOperators

private theorem sum_fun_succ {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    (∑ g, f g) = ∑ a : Bool, ∑ t : Fin n → Bool, f (Fin.cons a t) := by
  classical
  calc
    _ = ∑ p : Bool × (Fin n → Bool), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
        _ _ (fun p => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

private theorem sum_fun_zero (f : (Fin 0 → Bool) → ℝ) :
    (∑ g, f g) = f Fin.elim0 := by
  classical
  rw [Fintype.sum_unique]
  rfl

private lemma edge_active : (4723311021 : ℝ) / 10^10 ≤ weightedLog (28019 / 20000 : ℝ) ∧
    weightedLog (28019 / 20000 : ℝ) ≤ (4723311022 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (28019 / 20000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

private lemma edge_mixed : (-392802320 : ℝ) / 10^10 ≤ weightedLog (191981 / 200000 : ℝ) ∧
    weightedLog (191981 / 200000 : ℝ) ≤ (-392802319 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (191981 / 200000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

private lemma edge_inactive : (40175273 : ℝ) / 10^10 ≤ weightedLog (2008019 / 2000000 : ℝ) ∧
    weightedLog (2008019 / 2000000 : ℝ) ≤ (40175274 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (2008019 / 2000000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

private lemma star_active_0 : (200627694 : ℝ) / 10^10 ≤ weightedLog (32635735047042161 / 32000000000000000 : ℝ) ∧
    weightedLog (32635735047042161 / 32000000000000000 : ℝ) ≤ (200627695 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (32635735047042161 / 32000000000000000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

private lemma star_active_1 : (-652929817 : ℝ) / 10^10 ≤ weightedLog (149178638765355721 / 160000000000000000 : ℝ) ∧
    weightedLog (149178638765355721 / 160000000000000000 : ℝ) ≤ (-652929816 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (149178638765355721 / 160000000000000000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

private lemma star_active_2 : (900782821 : ℝ) / 10^10 ≤ weightedLog (4345780559295127 / 4000000000000000 : ℝ) ∧
    weightedLog (4345780559295127 / 4000000000000000 : ℝ) ≤ (900782822 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (4345780559295127 / 4000000000000000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

private lemma star_active_3 : (5685764872 : ℝ) / 10^10 ≤ weightedLog (2354587084283263 / 1600000000000000 : ℝ) ∧
    weightedLog (2354587084283263 / 1600000000000000 : ℝ) ≤ (5685764873 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (2354587084283263 / 1600000000000000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

private lemma star_active_4 : (16194452767 : ℝ) / 10^10 ≤ weightedLog (170805413126483 / 80000000000000 : ℝ) ∧
    weightedLog (170805413126483 / 80000000000000 : ℝ) ≤ (16194452768 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (170805413126483 / 80000000000000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

private lemma star_active_5 : (36824516287 : ℝ) / 10^10 ≤ weightedLog (10181295042161 / 3200000000000 : ℝ) ∧
    weightedLog (10181295042161 / 3200000000000 : ℝ) ≤ (36824516291 : ℝ) / 10^10 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (log_interval (10181295042161 / 3200000000000 : ℝ) 16 (by norm_num))
  norm_num [Finset.sum_range_succ] at hl hu
  norm_num [weightedLog]
  exact ⟨by linarith, by linarith⟩

theorem explicit_negative :
    consistent trialWeight trialMagnetization ∧
      (∀ a, |trialMagnetization a| < 1) ∧
      -8 / 10^6 < complexity 4 trialLambda trialWeight trialMagnetization ∧
      complexity 4 trialLambda trialWeight trialMagnetization < -7 / 10^6 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, ?_⟩
    · cases a <;> norm_num [trialWeight, trialMagnetization]
    · simp [trialWeight]
      norm_num
    · simp [trialWeight, trialMagnetization]
      norm_num
  · intro a
    cases a <;> norm_num [trialMagnetization]
  · simp only [complexity, edgeWeight, vertexWeight, sum_fun_succ, sum_fun_zero,
      Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.cons_zero, Fin.cons_succ]
    simp [trialLambda, trialMagnetization, trialWeight]
    norm_num
    constructor <;> linarith [
      edge_active.1, edge_active.2, edge_mixed.1, edge_mixed.2, edge_inactive.1,
      edge_inactive.2, star_active_0.1, star_active_0.2, star_active_1.1,
      star_active_1.2, star_active_2.1, star_active_2.2, star_active_3.1,
      star_active_3.2, star_active_4.1, star_active_4.2, star_active_5.1, star_active_5.2]

theorem witness_strictly_subcritical : (4 : ℝ) * trialLambda^2 = 9801/10000 ∧
    (4 : ℝ) * trialLambda^2 < 1 := by
  norm_num [trialLambda]

theorem binary_counterexample :
    consistent trialWeight trialMagnetization ∧
      complexity 4 trialLambda trialWeight trialMagnetization < 0 ∧
      ¬ reconstructible 4 trialLambda := by
  refine ⟨explicit_negative.1, (explicit_negative.2.2.2).trans (by norm_num), ?_⟩
  exact (strict_nonreconstruction 4 trialLambda (by norm_num [trialLambda])
    witness_strictly_subcritical.2).2

end NegativeComplexity
