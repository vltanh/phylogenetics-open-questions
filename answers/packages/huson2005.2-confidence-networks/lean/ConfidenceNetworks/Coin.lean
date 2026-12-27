module

public import ConfidenceNetworks.Defs

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem mass_nonneg (α : ℝ) (k : Fin (n+1)) : 0 ≤ rankMass α k :=
  le_max_left _ _

theorem rank_coin (α : ℝ) (hn : 0 < n) (ha : 0 < α ∧ α < 1) :
    (∑ k : Fin (n+1), rankMass α k) = 1 ∧
    (∑ k : Fin (n+1), rankMass α k * (k.val : ℝ)) = n * (1 - α) := by
  let r := (n : ℝ) * (1 - α)
  have hn' : (0 : ℝ) < n := by positivity
  have hr : 0 ≤ r := mul_nonneg hn'.le (sub_nonneg.mpr ha.2.le)
  have hl : r < n := by unfold r; nlinarith [ha.1]
  let m := ⌊r⌋₊
  have hm : m < n := (Nat.floor_lt hr).mpr hl
  let i : Fin (n+1) := ⟨m, by omega⟩
  let j : Fin (n+1) := ⟨m+1, by omega⟩
  have he : i ≠ j := by simp [i, j, Fin.ext_iff]
  have h1 : (m : ℝ) ≤ r := Nat.floor_le hr
  have h2 : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
  have h0 (k : Fin (n+1)) (_ : k ∈ univ) (hk : k ∉ ({i,j} : Finset _)) : rankMass α k = 0 := by
    simp only [mem_insert, mem_singleton, Fin.ext_iff, i, j] at hk
    change max 0 (1 - |(k.val : ℝ) - r|) = 0
    apply max_eq_left
    rcases (show k.val + 1 ≤ m ∨ m + 2 ≤ k.val by omega) with hs | hs
    · have : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast hs
      linarith [neg_le_abs ((k.val : ℝ) - r)]
    · have : (m : ℝ) + 2 ≤ k.val := by exact_mod_cast hs
      linarith [le_abs_self ((k.val : ℝ) - r)]
  have hi : rankMass α i = 1 + (m : ℝ) - r := by
    change max 0 (1 - |(m : ℝ) - r|) = _
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  have hj : rankMass α j = r - (m : ℝ) := by
    change max 0 (1 - |((m + 1 : ℕ) : ℝ) - r|) = _
    rw [Nat.cast_add, Nat.cast_one, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  constructor
  · rw [← sum_subset (subset_univ {i,j}) h0, sum_pair he, hi, hj]
    ring
  · rw [← sum_subset (subset_univ {i,j}) (fun k hk h => by rw [h0 k hk h, zero_mul]),
        sum_pair he, hi, hj]
    change _ = r
    simp only [i, j, Nat.cast_add, Nat.cast_one]
    ring

theorem mix_uniform {μ : Measure Ω} {α : ℝ} (hn : 0 < n) (ha : 0 < α ∧ α < 1)
    (E : Ω → Fin (n+1) → Prop) (hE : ∀ k, μ.real {ω | E ω k} = (k.val : ℝ) / n) :
    probability μ α n E = 1 - α := by
  have h (k) : (μ {ω | E ω k}).toReal = (k.val : ℝ) / n := hE k
  unfold probability
  simp only [h, ← mul_div_assoc, ← sum_div, (rank_coin α hn ha).2]
  field_simp

end ConfidenceNetworks
