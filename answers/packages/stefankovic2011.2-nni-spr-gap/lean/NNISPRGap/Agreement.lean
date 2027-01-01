module

public import NNISPRGap.Source
public import NNISPRGap.Rare

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

theorem probability_error {E X : Type} [Fintype E] [Fintype X] {a : E → ℝ} (ha : legal a)
    (f : Report E X) (A : X → Prop) (B : (E → Letter) → Prop)
    (h : ∀ z, (flips z).card < 2 → (A (f z) ↔ B z)) :
    |chance (site f a) A - chance (massAt a) B| ≤ total a ^ 2 := by
  have hsite : chance (site f a) A = ∑ z, if A (f z) then massAt a z else 0 := by
    unfold chance site
    rw [← Finset.sum_filter, Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  rw [hsite, chance, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (many_changes ha))
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : 2 ≤ (flips z).card
  · have hpos := (assignment_law ha).1 z
    by_cases hA : A (f z) <;> by_cases hB : B z <;>
      simp [hz, hA, hB, abs_of_nonneg hpos, hpos]
  · simp [hz, h z (lt_of_not_ge hz)]

theorem edge_chance {E : Type} [Fintype E] {a : E → ℝ} (ha : legal a) (e : E) :
    chance (massAt a) (fun z => z e ≠ 0) = a e := by
  have hsum : (∑ t, change (a e) t * if t ≠ 0 then 1 else 0) = a e := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_ne']
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), (change_valid (ha e)).1.2]
    simp [change]
  calc
    _ = ∑ z, massAt a z * if z e ≠ 0 then 1 else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z e = 0 <;> simp [hz]
    _ = _ := by
      rw [← resample ha e (fun z ↦ if z e ≠ 0 then 1 else 0)]
      simp only [Function.update_self, hsum, ← Finset.sum_mul, (assignment_law ha).2, one_mul]

end NNISPRGap
