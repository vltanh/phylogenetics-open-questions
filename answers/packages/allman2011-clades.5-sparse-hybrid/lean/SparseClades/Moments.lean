import SparseClades.Recovery

namespace SparseClades

open Finset

-- Match the Challenge's ambient universe reservation; no theorem gains this variable.
variable {α : Type*} [DecidableEq α]

/-- Finite weighted union bound for simultaneous errors, without distributional shortcuts. -/
theorem simultaneous_second_moment_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (τ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hτ : 0 ≤ τ) :
    τ ^ 2 * badMass w err τ ≤
      ∑ j, weightedMean w (fun ω => (err ω j) ^ 2) := by
  classical
  unfold badMass weightedMean
  rw [Finset.mul_sum]
  calc
    (∑ ω, τ ^ 2 * (if ∃ j, τ < |err ω j| then w ω else 0)) ≤
        ∑ ω, ∑ j, w ω * (err ω j) ^ 2 := by
      apply Finset.sum_le_sum
      intro ω hω
      by_cases hb : ∃ j, τ < |err ω j|
      · simp only [hb, if_true]
        obtain ⟨j, hj⟩ := hb
        have hs : τ ^ 2 ≤ (err ω j) ^ 2 := by
          have h := pow_le_pow_left₀ hτ (le_of_lt hj) 2
          simpa only [sq_abs] using h
        calc
          τ ^ 2 * w ω ≤ w ω * (err ω j) ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hs (hw ω)]
          _ ≤ ∑ j, w ω * (err ω j) ^ 2 := by
            exact Finset.single_le_sum (fun j _ => mul_nonneg (hw ω) (sq_nonneg _))
              (Finset.mem_univ j)
      · simp only [hb, if_false, mul_zero]
        exact Finset.sum_nonneg (fun j _ => mul_nonneg (hw ω) (sq_nonneg _))
    _ = ∑ j, ∑ ω, w ω * (err ω j) ^ 2 := Finset.sum_comm

/-- Squaring an actual finite sum yields the complete diagonal/cross-moment sum. -/
theorem sum_second_moment_identity {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) :
    weightedMean w (fun ω => (∑ i, x i ω) ^ 2) =
      ∑ i, ∑ j, weightedMean w (fun ω => x i ω * x j ω) := by
  classical
  unfold weightedMean
  calc
    (∑ ω, w ω * (∑ i, x i ω) ^ 2) =
        ∑ ω, ∑ i, ∑ j, w ω * (x i ω * x j ω) := by
      apply Finset.sum_congr rfl
      intro ω hω
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ ω, w ω * (x i ω * x j ω) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

theorem uncorrelated_sum_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) (B : ℝ)
    (hcross : ∀ i j, i ≠ j → weightedMean w (fun ω => x i ω * x j ω) = 0)
    (hdiag : ∀ i, weightedMean w (fun ω => (x i ω) ^ 2) ≤ B ^ 2) :
    weightedMean w (fun ω => (∑ i, x i ω) ^ 2) ≤
      (Fintype.card ι : ℝ) * B ^ 2 := by
  classical
  rw [sum_second_moment_identity]
  calc
    (∑ i, ∑ j, weightedMean w (fun ω => x i ω * x j ω)) =
        ∑ i, weightedMean w (fun ω => (x i ω) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp only [pow_two]
      · intro j hj hji
        exact hcross i j (Ne.symm hji)
      · intro hn; exact False.elim (hn (Finset.mem_univ i))
    _ ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum (fun i hi => hdiag i)
    _ = (Fintype.card ι : ℝ) * B ^ 2 := by simp

theorem uncorrelated_average_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (x : ι → Ω → ℝ) (B : ℝ)
    (hm : 0 < (Fintype.card ι : ℝ))
    (hcross : ∀ i j, i ≠ j → weightedMean w (fun ω => x i ω * x j ω) = 0)
    (hdiag : ∀ i, weightedMean w (fun ω => (x i ω) ^ 2) ≤ B ^ 2) :
    weightedMean w (fun ω => ((∑ i, x i ω) / (Fintype.card ι : ℝ)) ^ 2) ≤
      B ^ 2 / (Fintype.card ι : ℝ) := by
  classical
  have hid : weightedMean w
      (fun ω => ((∑ i, x i ω) / (Fintype.card ι : ℝ)) ^ 2) =
      weightedMean w (fun ω => (∑ i, x i ω) ^ 2) / (Fintype.card ι : ℝ) ^ 2 := by
    unfold weightedMean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ω hω
    ring
  rw [hid]
  calc
    weightedMean w (fun ω => (∑ i, x i ω) ^ 2) / (Fintype.card ι : ℝ) ^ 2 ≤
        ((Fintype.card ι : ℝ) * B ^ 2) / (Fintype.card ι : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (uncorrelated_sum_bound w x B hcross hdiag) (sq_nonneg _)
    _ = B ^ 2 / (Fintype.card ι : ℝ) := by
      field_simp [ne_of_gt hm]
      <;> ring

/-- Exact moment budgets allow arbitrary dependence between different tests. -/
theorem simultaneous_budget_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (w : Ω → ℝ) (err : Ω → J → ℝ) (v : J → ℝ) (τ : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hτ : 0 ≤ τ)
    (hv : ∀ j, weightedMean w (fun ω => (err ω j) ^ 2) ≤ v j) :
    τ ^ 2 * badMass w err τ ≤ ∑ j, v j := by
  calc
    τ ^ 2 * badMass w err τ ≤ ∑ j, weightedMean w (fun ω => (err ω j) ^ 2) :=
      simultaneous_second_moment_bound w err τ hw hτ
    _ ≤ ∑ j, v j := Finset.sum_le_sum (fun j hj => hv j)

end SparseClades
