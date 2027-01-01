module

public import NNISPRGap.Resample

@[expose] public noncomputable section

namespace NNISPRGap

open Finset

open scoped Classical

private def changed (t : Letter) : ℝ := if t = 0 then 0 else 1

private theorem changed_nonneg (t : Letter) : 0 ≤ changed t := by
  unfold changed
  split <;> norm_num

private theorem changed_mass {b : ℝ} (hb : b ∈ Set.Icc 0 (3/4 : ℝ)) :
    (∑ t, change b t * changed t) = b := by
  rw [← add_sum_erase univ _ (mem_univ 0)]
  simp only [changed, ite_true, mul_zero, zero_add]
  calc
    _ = ∑ t ∈ univ.erase 0, change b t := by
      refine sum_congr rfl fun t ht => ?_
      rw [ite_eq_right (mem_erase.mp ht).1, mul_one]
    _ = b := by
      rw [sum_erase_eq_sub (mem_univ 0), (change_valid hb).1.2]
      simp [change]

private theorem edge_expectation {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) (i : E) :
    (∑ z, massAt a z * changed (z i)) = a i := by
  rw [← resample ha i (fun z => changed (z i))]
  simp only [Function.update_self, changed_mass (ha i)]
  rw [← sum_mul, (assignment_law ha).2, one_mul]

private theorem pair_expectation {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {i j : E} (hne : j ≠ i) :
    (∑ z, massAt a z * (changed (z i) * changed (z j))) = a i * a j := by
  rw [← resample ha i (fun z => changed (z i) * changed (z j))]
  simp only [Function.update_self, Function.update_of_ne hne, ← mul_assoc, ← sum_mul,
    changed_mass (ha i)]
  calc
    _ = a i * ∑ z, massAt a z * changed (z j) := by
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      ring
    _ = _ := by rw [edge_expectation ha j]

/-- **Lemma 2** (`lem:site`). Bound on the mass of assignments with at least two changes. -/
theorem many_changes {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) :
    (∑ z, if 2 ≤ (flips z).card then massAt a z else 0) ≤ total a ^ 2 := by
  have hn (z : E → Letter) (i j : E) :
      0 ≤ massAt a z * (changed (z i) * changed (z j)) :=
    mul_nonneg ((assignment_law ha).1 z) (mul_nonneg (changed_nonneg _) (changed_nonneg _))
  calc
    _ ≤ ∑ z, ∑ i, ∑ j ∈ univ.erase i, massAt a z * (changed (z i) * changed (z j)) := by
      refine sum_le_sum fun z _ => ?_
      have hs (i : E) :
          0 ≤ ∑ j ∈ univ.erase i, massAt a z * (changed (z i) * changed (z j)) :=
        sum_nonneg fun j _ => hn z i j
      split
      · rename_i hz
        obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hz
        have hpair := single_le_sum (fun j _ => hn z i j)
          (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
        have hsum := hpair.trans (single_le_sum (fun i _ => hs i) (mem_univ i))
        simpa only [changed, ite_eq_right (mem_filter.mp hi).2,
          ite_eq_right (mem_filter.mp hj).2, mul_one] using hsum
      · exact sum_nonneg fun i _ => hs i
    _ ≤ ∑ i, ∑ j, a i * a j := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      calc
        _ = ∑ j ∈ univ.erase i, a i * a j :=
          sum_congr rfl fun j hj => pair_expectation ha (mem_erase.mp hj).1
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ =>
          mul_nonneg (ha i).1 (ha j).1
    _ = _ := by simp only [total, pow_two, ← mul_sum, ← sum_mul]

theorem some_changes {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) :
    (∑ z, if 1 ≤ (flips z).card then massAt a z else 0) ≤ total a := by
  calc
    _ ≤ ∑ z, ∑ i, massAt a z * changed (z i) := by
      refine sum_le_sum fun z _ => ?_
      have hn (i : E) : 0 ≤ massAt a z * changed (z i) :=
        mul_nonneg ((assignment_law ha).1 z) (changed_nonneg _)
      split
      · rename_i hz
        obtain ⟨i, hi⟩ := one_le_card.mp hz
        have hs := single_le_sum (fun i _ => hn i) (mem_univ i)
        simpa only [changed, ite_eq_right (mem_filter.mp hi).2, mul_one] using hs
      · exact sum_nonneg fun i _ => hn i
    _ = _ := by
      rw [sum_comm, total]
      exact sum_congr rfl fun i _ => edge_expectation ha i

end NNISPRGap
