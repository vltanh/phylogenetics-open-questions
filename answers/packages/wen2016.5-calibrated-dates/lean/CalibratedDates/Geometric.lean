module

public import CalibratedDates.Core

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

variable {ρ : ℝ} {a : ℕ → ℝ}

theorem mass_one (h : ErrorRate ρ) :
    (∀ k, 0 < weight ρ k) ∧ HasSum (weight ρ) 1 := by
  refine ⟨fun k => mul_pos (sub_pos.mpr h.2) (pow_pos h.1 k), ?_⟩
  have hh := (hasSum_geometric_of_lt_one h.1.le h.2).mul_left (1-ρ)
  rw [mul_inv_cancel₀ (sub_pos.mpr h.2).ne'] at hh
  exact hh

private theorem summable_weighted (h : ErrorRate ρ) (ha : InRange a) :
    Summable (fun k => weight ρ k * a k) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg ((mass_one h).1 k).le (ha k).1)
    (fun k => mul_le_of_le_one_right ((mass_one h).1 k).le (ha k).2) (mass_one h).2.summable

theorem tilted_range (h : ErrorRate ρ) (ha : InRange a) : tilted ρ a ∈ Set.Icc 0 1 := by
  refine ⟨tsum_nonneg (fun k => mul_nonneg ((mass_one h).1 k).le (ha k).1), ?_⟩
  refine le_trans ((summable_weighted h ha).tsum_le_tsum ?_ (mass_one h).2.summable)
    (mass_one h).2.tsum_eq.le
  exact fun k => mul_le_of_le_one_right ((mass_one h).1 k).le (ha k).2

theorem tilted_positive (h : ErrorRate ρ) (ha : InRange a) :
    0 < tilted ρ a ↔ ∃ k, 0 < a k := by
  constructor
  · contrapose!
    intro he
    have hz : ∀ k, a k = 0 := fun k => le_antisymm (he k) (ha k).1
    simp [tilted,hz]
  · rintro ⟨k,hk⟩
    exact (summable_weighted h ha).tsum_pos
      (fun i => mul_nonneg ((mass_one h).1 i).le (ha i).1) k (mul_pos ((mass_one h).1 k) hk)

theorem tilted_tail (h : ErrorRate ρ) (ha : InRange a) (m : ℕ) :
    tilted ρ a = partialSum ρ a m + ρ^m * tilted ρ (fun i => a (i+m)) := by
  unfold tilted partialSum
  rw [← (summable_weighted h ha).sum_add_tsum_nat_add m, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun i => by unfold weight; rw [pow_add]; ring

theorem truncation (h : ErrorRate ρ) (ha : InRange a) (m : ℕ) :
    0 ≤ partialSum ρ a m ∧ tilted ρ a - partialSum ρ a m ∈ Set.Icc 0 (ρ^m) := by
  have hs := tilted_range h (a := fun i => a (i+m)) (fun i => ha (i+m))
  rw [tilted_tail h ha m, add_sub_cancel_left]
  exact ⟨sum_nonneg (fun k _ => mul_nonneg ((mass_one h).1 k).le (ha k).1),
    mul_nonneg (pow_nonneg h.1.le _) hs.1, mul_le_of_le_one_right (pow_nonneg h.1.le _) hs.2⟩

end CalibratedDates
