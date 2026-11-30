module

public import SandwichUniqueness.Core

@[expose] public section

namespace SandwichUniqueness

variable {α : Type*} [DecidableEq α]

theorem pruneStep_subset (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) (e : α) : pruneStep oracle L U e ⊆ U := by
  unfold pruneStep
  split_ifs
  · exact Finset.erase_subset e U
  · exact Finset.Subset.refl U

theorem prune_subset (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) (xs : List α) : prune oracle L xs U ⊆ U := by
  induction xs generalizing U with
  | nil => exact Finset.Subset.refl U
  | cons e rest ih =>
      exact (ih (pruneStep oracle L U e)).trans (pruneStep_subset oracle L U e)

theorem pruneStep_hasSolution (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (e : α) (hs : HasSolution P L U) :
    HasSolution P L (pruneStep oracle L U e) := by
  unfold pruneStep
  split_ifs with h
  · exact (ho L (U.erase e)).mp h
  · exact hs

theorem prune_hasSolution (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (xs : List α) (hs : HasSolution P L U) :
    HasSolution P L (prune oracle L xs U) := by
  induction xs generalizing U with
  | nil => exact hs
  | cons e rest ih =>
      exact ih (pruneStep oracle L U e)
        (pruneStep_hasSolution P oracle ho L U e hs)

theorem erase_subset_erase {A B : Finset α} (hAB : A ⊆ B) (e : α) :
    A.erase e ⊆ B.erase e := by
  intro x hx
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
  exact Finset.mem_erase.mpr ⟨hne, hAB hmem⟩

/-- A processed element that remains cannot be omitted by any feasible subcompletion. -/
theorem prune_blocks_processed (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (xs : List α) (e : α)
    (hex : e ∈ xs) (he : e ∈ prune oracle L xs U) :
    ¬ HasSolution P L ((prune oracle L xs U).erase e) := by
  classical
  induction xs generalizing U with
  | nil => simp at hex
  | cons a rest ih =>
      rcases List.mem_cons.mp hex with hsame | hrest
      · subst a
        by_cases htest : oracle L (U.erase e) = true
        · have hstep : pruneStep oracle L U e = U.erase e := by
            simp [pruneStep, htest]
          have hsub := prune_subset oracle L (pruneStep oracle L U e) rest
          have hmem : e ∈ pruneStep oracle L U e := hsub he
          rw [hstep] at hmem
          exact False.elim (Finset.not_mem_erase e U hmem)
        · have hblocked : ¬ HasSolution P L (U.erase e) := by
            intro hs
            exact htest ((ho L (U.erase e)).mpr hs)
          intro hs
          apply hblocked
          exact solution_mono_upper P L _ _
            (erase_subset_erase (prune_subset oracle L U (e :: rest)) e) hs
      · exact ih (pruneStep oracle L U a) hrest he

/-- Oracle infeasibility after each single deletion certifies inclusion-minimality. -/
theorem blocked_upper_is_minimal (P : Finset α → Prop) (L U : Finset α)
    (hs : HasSolution P L U)
    (hb : ∀ e ∈ U, ¬ HasSolution P L (U.erase e)) : Minimal P L U U := by
  classical
  have hleast : ∀ H, Feasible P L U H → U ⊆ H := by
    intro H hH e he
    by_contra hn
    exact hb e he ((omission_iff P L U e).mpr ⟨H, hH, hn⟩)
  obtain ⟨H, hH⟩ := hs
  have hEq : H = U := Finset.Subset.antisymm hH.2.1 (hleast H hH)
  have hU : Feasible P L U U := by simpa only [hEq] using hH
  exact ⟨hU, fun K hK _ => hleast K hK⟩

theorem minimal_lift_upper (P : Finset α → Prop) (L V U H : Finset α)
    (hVU : V ⊆ U) (hH : Minimal P L V H) : Minimal P L U H := by
  refine ⟨⟨hH.1.1, hH.1.2.1.trans hVU, hH.1.2.2⟩, ?_⟩
  intro K hK hKH
  exact hH.2 K ⟨hK.1, hKH.trans hH.1.2.1, hK.2.2⟩ hKH

theorem prune_minimal (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (xs : List α) (hs : HasSolution P L U)
    (hcover : ∀ e ∈ U, e ∉ L → e ∈ xs) :
    Minimal P L U (prune oracle L xs U) := by
  classical
  have hsub := prune_subset oracle L U xs
  apply minimal_lift_upper P L _ U _ hsub
  apply blocked_upper_is_minimal P L _ (prune_hasSolution P oracle ho L U xs hs)
  intro e he
  by_cases hel : e ∈ L
  · rintro ⟨H, hLH, hHU, _⟩
    exact Finset.not_mem_erase e _ (hHU (hLH hel))
  · exact prune_blocks_processed P oracle ho L U xs e (hcover e (hsub he) hel) he

theorem minimalOutput_correct (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hs : HasSolution P L U) :
    Minimal P L U (minimalOutput oracle L U) := by
  apply prune_minimal P oracle ho L U (U \ L).toList hs
  intro e he hel
  exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨he, hel⟩)

theorem pruneWithCost_eq (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) (xs : List α) :
    pruneWithCost oracle L xs U = (prune oracle L xs U, xs.length) := by
  induction xs generalizing U with
  | nil => rfl
  | cons e rest ih => simp [pruneWithCost, prune, ih]

theorem minimalOutput_query_count (oracle : Finset α → Finset α → Bool)
    (L U : Finset α) :
    (pruneWithCost oracle L (U \ L).toList U).2 = (U \ L).card := by
  rw [pruneWithCost_eq]
  simp

/-- The second self-reduction starts with an omitted unforced element. -/
theorem second_minimal_output (P : Finset α → Prop)
    (oracle : Finset α → Finset α → Bool) (ho : OracleCorrect P oracle)
    (L U : Finset α) (hs : HasSolution P L U)
    (hbad : ¬ P (core P L U)) :
    ∃ e, e ∈ minimalOutput oracle L U ∧ e ∉ core P L U ∧
      Minimal P L U (minimalOutput oracle L (U.erase e)) ∧
      e ∉ minimalOutput oracle L (U.erase e) ∧
      minimalOutput oracle L (U.erase e) ≠ minimalOutput oracle L U := by
  classical
  let M := minimalOutput oracle L U
  have hM : Minimal P L U M := minimalOutput_correct P oracle ho L U hs
  have hnot : ¬ M ⊆ core P L U := by
    intro hMc
    have hEq : core P L U = M :=
      Finset.Subset.antisymm (core_subset_feasible P L U M hM.1) hMc
    apply hbad
    rw [hEq]
    exact hM.1.2.2
  change ¬ (∀ e, e ∈ M → e ∈ core P L U) at hnot
  push_neg at hnot
  obtain ⟨e, heM, hec⟩ := hnot
  have heU : e ∈ U := hM.1.2.1 heM
  have hs' : HasSolution P L (U.erase e) := by
    by_contra hn
    exact hec ((mem_core_iff_no_omission P L U e heU).mpr hn)
  have hN := minimalOutput_correct P oracle ho L (U.erase e) hs'
  have hne : e ∉ minimalOutput oracle L (U.erase e) := by
    intro heN
    exact Finset.not_mem_erase e U (hN.1.2.1 heN)
  refine ⟨e, heM, hec,
    minimal_lift_upper P L (U.erase e) U _ (Finset.erase_subset e U) hN, hne, ?_⟩
  intro hEq
  apply hne
  rw [hEq]
  exact heM

theorem distinct_minimals_incomparable (P : Finset α → Prop)
    (L U M N : Finset α) (hM : Minimal P L U M) (hN : Minimal P L U N)
    (hne : M ≠ N) : ¬ M ⊆ N ∧ ¬ N ⊆ M := by
  constructor
  · intro hMN
    exact hne (Finset.Subset.antisymm hMN (hN.2 M hM.1 hMN))
  · intro hNM
    exact hne (Finset.Subset.antisymm (hM.2 N hN.1 hNM) hNM)

theorem witness_query_bound (L U : Finset α) (e : α) :
    (coreQueries L U).length + (U \ L).card + ((U.erase e) \ L).card ≤
      3 * (U \ L).card + 1 := by
  have hsub : (U.erase e) \ L ⊆ U \ L := by
    intro x hx
    obtain ⟨hxu, hxL⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hxu).2, hxL⟩
  have hcard := Finset.card_le_card hsub
  rw [core_query_count]
  omega

end SandwichUniqueness
