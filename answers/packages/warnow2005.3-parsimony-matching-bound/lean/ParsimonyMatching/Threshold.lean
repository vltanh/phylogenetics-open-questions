module

public import ParsimonyMatching.Discount

@[expose] public noncomputable section

open ParsimonyMatching Finset

namespace ParsimonyMatchingProof

/-- `thm:threshold` Disjoint unit pairs saturating a smaller side give an exact two-regime formula. -/
theorem crossing_block_optimum {X : Type} [Fintype X] [DecidableEq X]
    (weight : Finset X → ℚ) (edges : Finset (Finset X)) (s : Finset X)
    (hx : 5 ≤ Fintype.card X) (hm : isMatching edges)
    (hunit : ∀ p ∈ edges, weight p = 1) (hw : 0 ≤ weight s) (hs : nontrivial s)
    (hsat : edges.card = s.card) (hside : s.card ≤ (opposite s).card)
    (hcross : ∀ p ∈ edges, ¬compatible s p) :
    let opt := min (2 * (edges.card : ℚ) + weight s) (edges.card + weight s * edges.card)
    (∀ f, binarySystem f → opt ≤ binaryScore weight edges f + binaryScore weight {s} f) ∧
    ∃ f, binarySystem f ∧ binaryScore weight edges f + binaryScore weight {s} f = opt := by
  classical
  have he (f : Finset (Finset X)) :
      binaryScore weight edges f + binaryScore weight {s} f =
       2 * (edges.card : ℚ) - (edges.filter (displays f)).card +
        weight s * binaryLength f s := by
    have hu (m : Finset (Finset X)) (h : m ⊆ edges) : weightOf weight m = m.card := by
      unfold weightOf
      rw [sum_congr rfl (show ∀ p ∈ m, weight p = 1 from fun _ hp => hunit _ (h hp))]
      simp
    rw [binary_score_eq weight edges f hx hm.1]
    unfold doubletonCost cherryWeight
    rw [hu edges (Subset.refl _), hu _ (filter_subset _ _)]
    simp [binaryScore]
  constructor
  · intro f hf
    rw [he]
    let m := edges.filter (displays f)
    have hsub : m ⊆ edges := filter_subset _ _
    have hmatch : isMatching m :=
      ⟨fun _ h => hm.1 _ (hsub h),fun _ h _ h' => hm.2 _ (hsub h) _ (hsub h')⟩
    obtain ⟨hl,hex⟩ := crossing_changes f m s hf hmatch
      (fun _ h => (mem_filter.mp h).2) (fun _ h => hcross _ (hsub h))
    have hu : (m.card : ℚ) ≤ edges.card := by exact_mod_cast card_le_card hsub
    have hl' : (m.card : ℚ) ≤ binaryLength f s := by exact_mod_cast hl
    by_cases ha : m.card < edges.card
    · have hh : (m.card : ℚ) + 1 ≤ binaryLength f s := by
        exact_mod_cast hex (by rw [min_eq_left hside,← hsat]; exact ha)
      by_cases hw' : 1 ≤ weight s
      · apply min_le_of_left_le
        nlinarith [mul_le_mul_of_nonneg_left hh hw,
          mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℚ) m.card)]
      apply min_le_of_right_le
      nlinarith [mul_le_mul_of_nonneg_left hl' hw,
        mul_le_mul_of_nonneg_right (le_of_not_ge hw') (sub_nonneg.mpr hu)]
    apply min_le_of_right_le
    have hl'' : (edges.card : ℚ) ≤ binaryLength f s := by exact_mod_cast (le_of_not_gt ha).trans hl
    linarith [mul_le_mul_of_nonneg_left hl'' hw]
  rcases le_total (2 * (edges.card : ℚ) + weight s) (edges.card + weight s * edges.card) with h|h
  · have hc : compatibleFamily ({s} : Finset (Finset X)) := by
      simp only [compatibleFamily,mem_singleton,forall_eq]; exact comp_refl s
    obtain ⟨f,hf,hext⟩ := binary_completion {s} (by omega) hc (by simpa)
    have hd := hext _ (mem_singleton_self _)
    have hn : edges.filter (displays f) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      exact hcross _ (mem_filter.mp hp).1 (display_comp hf.1 hd (mem_filter.mp hp).2)
    refine ⟨f,hf,?_⟩
    rw [he,min_eq_left h,hn,(length_one_iff f s hs).mpr hd]
    simp
  have hc : compatibleFamily edges := by
    intro p hp q hq
    by_cases heq : p = q
    · rw [heq]; exact comp_refl _
    exact Or.inl (hm.2 _ hp _ hq heq)
  have ht : ∀ p ∈ edges, nontrivial p := by
    intro p hp
    simp only [nontrivial,card_opposite,hm.1 p hp]
    omega
  obtain ⟨f,hf,hd⟩ := binary_completion edges (by omega) hc ht
  have hl := (crossing_changes f edges s hf hm hd hcross).1
  obtain ⟨j,hj,hc⟩ := pendant_changes f s
  have heq := le_antisymm ((length_ub hj).trans_eq (hc.trans hsat.symm)) hl
  refine ⟨f,hf,?_⟩
  rw [he,min_eq_right h,filter_eq_self.mpr hd,heq]
  ring

/-- `prop:force` The incumbent margin forces a nontrivial residual site to cost one change. -/
theorem binary_incumbent {X : Type} [Fintype X] [DecidableEq X]
    (f : Finset (Finset X)) (s : Finset X) (U L w other : ℚ)
    (hs : nontrivial s) (hw : 0 ≤ w) (hl : L ≤ other + w)
    (hu : other + w * binaryLength f s ≤ U) (hforce : U < L + w) :
    displays f s := by
  apply incumbent_forces_split U L w _ _ hu hforce
  intro hn
  have hp := length_pos f hs
  have hne := mt (length_one_iff f s hs).mp hn
  have htwo : (2 : ℚ) ≤ binaryLength f s := by
    exact_mod_cast (show 2 ≤ binaryLength f s by omega)
  linarith [mul_le_mul_of_nonneg_left htwo hw]

end ParsimonyMatchingProof
