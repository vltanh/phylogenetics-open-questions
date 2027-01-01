module

public import NNISPRGap.Rare

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem unique_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} (z₀ : E → Letter)
    (h : ∀ z, f z = x → (flips z).card < 2 → z = z₀) :
    site f a x ≤ massAt a z₀ + total a ^ 2 := by
  have hn := (assignment_law ha).1
  have hsum : site f a x ≤ ∑ z, ((if z = z₀ then massAt a z else 0) +
      if 2 ≤ (flips z).card then massAt a z else 0) := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hm : f z = x
    · rw [ite_eq_left hm]
      by_cases h2 : 2 ≤ (flips z).card
      · rw [ite_eq_left h2]
        exact le_add_of_nonneg_left (by split <;> simp [hn])
      · rw [ite_eq_right h2, ite_eq_left (h z hm (lt_of_not_ge h2)), add_zero]
    · rw [ite_eq_right hm]
      exact add_nonneg (by split <;> simp [hn]) (by split <;> simp [hn])
  rw [Finset.sum_add_distrib] at hsum
  simpa using hsum.trans (add_le_add le_rfl (many_changes ha))

theorem absent_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} (h : ∀ z, f z = x → 2 ≤ (flips z).card) :
    site f a x ≤ total a ^ 2 := by
  refine le_trans ?_ (many_changes ha)
  apply Finset.sum_le_sum
  intro z _
  by_cases he : f z = x
  · rw [ite_eq_left he, ite_eq_left (h z he)]
  · rw [ite_eq_right he]
    split <;> simp [(assignment_law ha).1]

theorem varied_site {E X : Type} [Fintype E] {a : E → ℝ} (ha : legal a)
    {f : Report E X} {x : X} (h : f 0 ≠ x) : site f a x ≤ total a := by
  refine le_trans ?_ (some_changes ha)
  apply Finset.sum_le_sum
  intro z _
  by_cases he : f z = x
  · have hne : z ≠ 0 := by rintro rfl; exact h he
    have hs : (flips z).Nonempty := by
      by_contra hem
      apply hne
      funext e
      by_contra hne'
      exact hem ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
    rw [ite_eq_left he, ite_eq_left (show 1 ≤ (flips z).card from Finset.card_pos.mpr hs)]
  · rw [ite_eq_right he]
    split <;> simp [(assignment_law ha).1]


end NNISPRGap
