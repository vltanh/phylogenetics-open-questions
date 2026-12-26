import Mathlib

/-!
Finite product saturation used for the characterization of all maximizers.
The statement permits zero scores but requires positive upper factors.
It is independent of how the site-indexed scores are generated.
-/

namespace TrivialAlignment

theorem list_product_eq_iff {ι : Type*} (items : List ι) (score bound : ι → ℝ)
    (hscore : ∀ i ∈ items, 0 ≤ score i)
    (hle : ∀ i ∈ items, score i ≤ bound i)
    (hbound : ∀ i ∈ items, 0 < bound i) :
    (items.map score).prod = (items.map bound).prod ↔
      ∀ i ∈ items, score i = bound i := by
  induction items with
  | nil => simp
  | cons a items ih =>
      have hscoreTail : ∀ i ∈ items, 0 ≤ score i := by
        intro i hi
        exact hscore i (List.mem_cons_of_mem a hi)
      have hleTail : ∀ i ∈ items, score i ≤ bound i := by
        intro i hi
        exact hle i (List.mem_cons_of_mem a hi)
      have hboundTail : ∀ i ∈ items, 0 < bound i := by
        intro i hi
        exact hbound i (List.mem_cons_of_mem a hi)
      have ihTail := ih hscoreTail hleTail hboundTail
      have htailLe : (items.map score).prod ≤ (items.map bound).prod :=
        List.prod_map_le_prod_map₀ score bound hscoreTail hleTail
      have htailPos : 0 < (items.map bound).prod := by
        apply List.prod_pos
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact hboundTail i hi
      constructor
      · intro heq
        simp only [List.map_cons, List.prod_cons] at heq
        have hhead : score a = bound a := by
          apply le_antisymm (hle a (by simp))
          by_contra hn
          have hstrict : score a < bound a := lt_of_not_ge hn
          have hprodStrict : score a * (items.map score).prod <
              bound a * (items.map bound).prod :=
            (mul_le_mul_of_nonneg_left htailLe (hscore a (by simp))).trans_lt
              (mul_lt_mul_of_pos_right hstrict htailPos)
          exact (ne_of_lt hprodStrict) heq
        rw [hhead] at heq
        have htailEq := mul_left_cancel₀ (ne_of_gt (hbound a (by simp))) heq
        intro i hi
        rcases List.mem_cons.mp hi with hia | hi
        · subst i
          exact hhead
        · exact ihTail.mp htailEq i hi
      · intro hall
        have hhead : score a = bound a := hall a (by simp)
        have htail : (items.map score).prod = (items.map bound).prod :=
          ihTail.mpr (fun i hi => hall i (List.mem_cons_of_mem a hi))
        simp only [List.map_cons, List.prod_cons, hhead, htail]

/-- Reaching a common-word upper optimum requires both an optimal expansion
and equality in every column factor; the converse also holds. -/
theorem list_attainment_iff {ι : Type*} (items : List ι) (score bound : ι → ℝ)
    (target : ℝ) (hscore : ∀ i ∈ items, 0 ≤ score i)
    (hle : ∀ i ∈ items, score i ≤ bound i)
    (hbound : ∀ i ∈ items, 0 < bound i)
    (htarget : (items.map bound).prod ≤ target) :
    (items.map score).prod = target ↔
      (items.map bound).prod = target ∧ ∀ i ∈ items, score i = bound i := by
  have hprodLe := List.prod_map_le_prod_map₀ score bound hscore hle
  have hsat := list_product_eq_iff items score bound hscore hle hbound
  constructor
  · intro heq
    have htargetLe : target ≤ (items.map bound).prod := by
      rw [← heq]
      exact hprodLe
    have hbest : (items.map bound).prod = target := le_antisymm htarget htargetLe
    exact ⟨hbest, hsat.mp (heq.trans hbest.symm)⟩
  · rintro ⟨hbest, hpointwise⟩
    exact (hsat.mpr hpointwise).trans hbest

end TrivialAlignment
