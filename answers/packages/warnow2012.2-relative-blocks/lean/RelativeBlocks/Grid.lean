module
public import RelativeBlocks.EnergyDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma cut_mono (k b : ℕ) : Monotone (cut k b) := by
  exact fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

lemma cut_last (k b : ℕ) (hb : 0 < b) : cut k b b = k :=
  Nat.mul_div_cancel_left _ hb

lemma cut_bounds (k b j : ℕ) (hb : 0 < b) :
    (cut k b j:ℝ) ≤ j*(k:ℝ)/b ∧ j*(k:ℝ)/b ≤ (cut k b j:ℝ) + 1 := by
  have hb' : 0 < (b:ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Nat.div_mul_le_self (j*k) b
  · rw [div_le_iff₀ hb', add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := j*k) hb).le

lemma bin_disjoint (k b : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (bin k b i) (bin k b j) := by
  rw [Finset.disjoint_left]
  intro t ht hu
  obtain ⟨h1,h2⟩ := mem_Ico.mp ht
  obtain ⟨h3,h4⟩ := mem_Ico.mp hu
  rcases lt_or_gt_of_ne h with h|h
  · exact h2.not_ge ((cut_mono k b (Nat.succ_le_of_lt h)).trans h3)
  · exact h4.not_ge ((cut_mono k b (Nat.succ_le_of_lt h)).trans h1)

lemma bin_size (k b j : ℕ) :
    ((bin k b j).card : ℝ) = (cut k b (j+1):ℝ) - cut k b j := by
  rw [bin,Nat.card_Ico,Nat.cast_sub (cut_mono k b (Nat.le_succ j))]

lemma bin_total (k b : ℕ) (hb : 0 < b) :
    ∑ j ∈ range b, ((bin k b j).card:ℝ) = k := by
  simp only [bin_size]
  rw [sum_range_sub (fun j => (cut k b j:ℝ)), cut_last k b hb]
  simp [cut]

lemma bin_size_le (k b j : ℕ) (hb : 0 < b) :
    ((bin k b j).card:ℝ) ≤ (k:ℝ)/b + 1 := by
  have h1 := (cut_bounds k b j hb).2
  have h2 := (cut_bounds k b (j+1) hb).1
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_div] at h2
  rw [bin_size]
  linarith

lemma bin_cost (k b : ℕ) (hb : 0 < b) :
    ∑ j ∈ range b, ((bin k b j).card:ℝ)^2 ≤ k*((k:ℝ)/b+1) := by
  calc
    _ ≤ ∑ j ∈ range b, ((bin k b j).card:ℝ)*((k:ℝ)/b+1) := by
      refine sum_le_sum fun j _ => ?_
      rw [sq]; exact mul_le_mul_of_nonneg_left (bin_size_le k b j hb) (by positivity)
    _ = _ := by rw [← sum_mul,bin_total k b hb]

end RelativeBlocksProof
