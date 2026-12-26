import SplitConsensus.Defs

set_option autoImplicit false

namespace SplitConsensus
variable {α : Type*} [Fintype α] [DecidableEq α]

@[simp] theorem mem_consensus {I : Type*} (P : I → Family α) (A : Finset α) :
    A ∈ consensus P ↔ Selected P A := Iff.rfl

theorem laminar_symm {A B : Finset α} (h : Laminar A B) : Laminar B A := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem split_compatible_symm {A B : Finset α} (h : SplitCompatible A B) :
    SplitCompatible B A := by
  rcases h with h | h
  · exact Or.inl (laminar_symm h)
  · exact Or.inr (by simpa [Finset.union_comm] using h)

theorem compatible_of_laminar_compl_right {A B : Finset α}
    (h : Laminar A Bᶜ) : SplitCompatible A B := by
  rcases h with hd | hab | hba
  · left
    right
    left
    intro x hx
    by_contra hxb
    exact Finset.disjoint_left.mp hd hx (Finset.mem_compl.mpr hxb)
  · left
    left
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact (Finset.mem_compl.mp (hab hxa)) hxb
  · right
    apply Finset.eq_univ_of_forall
    intro x
    by_cases hxb : x ∈ B
    · exact Finset.mem_union.mpr (Or.inr hxb)
    · exact Finset.mem_union.mpr (Or.inl (hba (Finset.mem_compl.mpr hxb)))

theorem compatible_of_laminar_compls {A B : Finset α}
    (h : Laminar Aᶜ Bᶜ) : SplitCompatible A B := by
  rcases h with hd | hab | hba
  · right
    apply Finset.eq_univ_of_forall
    intro x
    by_cases hxa : x ∈ A
    · exact Finset.mem_union.mpr (Or.inl hxa)
    · have hxb : x ∈ B := by
        by_contra hxb
        exact Finset.disjoint_left.mp hd
          (Finset.mem_compl.mpr hxa) (Finset.mem_compl.mpr hxb)
      exact Finset.mem_union.mpr (Or.inr hxb)
  · left
    right
    right
    intro x hxb
    by_contra hxa
    exact (Finset.mem_compl.mp (hab (Finset.mem_compl.mpr hxa))) hxb
  · left
    right
    left
    intro x hxa
    by_contra hxb
    exact (Finset.mem_compl.mp (hba (Finset.mem_compl.mpr hxb))) hxa

theorem tree_splits_compatible {H : Family α} (hH : IsTree H)
    {A B : Finset α} (hA : CutSupport H A) (hB : CutSupport H B) :
    SplitCompatible A B := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact Or.inl (hH.laminar A hA B hB)
  · exact compatible_of_laminar_compl_right (hH.laminar A hA Bᶜ hB)
  · exact split_compatible_symm
      (compatible_of_laminar_compl_right (laminar_symm (hH.laminar Aᶜ hA B hB)))
  · exact compatible_of_laminar_compls (hH.laminar Aᶜ hA Bᶜ hB)

/-- The only extra split-compatibility case is harmless for two half-size sides. -/
theorem small_compatible_laminar {A B : Finset α}
    (hA : SplitConsensus.Small A) (hB : SplitConsensus.Small B) (h : SplitCompatible A B) : Laminar A B := by
  rcases h with h | hcover
  · exact h
  · have hcard := Finset.card_union_add_card_inter A B
    rw [hcover, Finset.card_univ] at hcard
    have hz : (A ∩ B).card = 0 := by
      unfold Small at hA hB
      omega
    exact Or.inl (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz))

theorem small_or_small_compl (A : Finset α) : Small A ∨ Small Aᶜ := by
  have h := Finset.card_add_card_compl A
  unfold Small
  omega

@[simp] theorem cut_support_compl (H : Family α) (A : Finset α) :
    CutSupport H Aᶜ ↔ CutSupport H A := by
  simp [CutSupport, or_comm]

theorem unanimous_cluster {I : Type*} (P : I → Family α) (A : Finset α)
    (h : ∀ i, A ∈ P i) : A ∈ consensus P := Or.inl h

theorem no_invented_cluster {I : Type*} [Nonempty I] (P : I → Family α)
    {A : Finset α} (h : A ∈ consensus P) : ∃ i, A ∈ P i := by
  rcases h with h | ⟨_, h, _⟩
  · exact ⟨Classical.choice inferInstance, h _⟩
  · exact h

theorem cluster_has_common_cut {I : Type*} (P : I → Family α)
    {A : Finset α} (h : A ∈ consensus P) : ∀ i, CutSupport (P i) A := by
  rcases h with h | ⟨_, _, h⟩
  · intro i
    exact Or.inl (h i)
  · exact h

theorem small_common_cut_survives {I : Type*} (P : I → Family α) (A : Finset α)
    (hsmall : Small A) (hcommon : ∀ i, CutSupport (P i) A) :
    CutSupport (consensus P) A := by
  classical
  by_cases hseen : ∃ i, A ∈ P i
  · exact Or.inl (Or.inr ⟨hsmall, hseen, hcommon⟩)
  · right
    apply unanimous_cluster
    intro i
    rcases hcommon i with hi | hi
    · exact (hseen ⟨i, hi⟩).elim
    · exact hi

/-- Exact split intersection: both preservation and absence of unsupported splits. -/
theorem cut_support_consensus {I : Type*} (P : I → Family α) (A : Finset α) :
    CutSupport (consensus P) A ↔ ∀ i, CutSupport (P i) A := by
  constructor
  · rintro (h | h)
    · exact cluster_has_common_cut P h
    · intro i
      exact (cut_support_compl (P i) A).mp (cluster_has_common_cut P h i)
  · intro hcommon
    rcases small_or_small_compl A with hs | hs
    · exact small_common_cut_survives P A hs hcommon
    · apply (cut_support_compl (consensus P) A).mp
      exact small_common_cut_survives P Aᶜ hs
        (fun i => (cut_support_compl (P i) A).mpr (hcommon i))

theorem exact_splits {I : Type*} [Nonempty I] (P : I → Family α) (A : Finset α) :
    HasSplit (consensus P) A ↔ ∀ i, HasSplit (P i) A := by
  constructor
  · rintro ⟨hA, hAc, hcut⟩ i
    exact ⟨hA, hAc, (cut_support_consensus P A).mp hcut i⟩
  · intro h
    obtain ⟨hA, hAc, _⟩ := h (Classical.choice inferInstance)
    exact ⟨hA, hAc, (cut_support_consensus P A).mpr (fun i => (h i).2.2)⟩

/-- Closure is proved for the actual hierarchy axioms, without assuming tree realizability. -/
theorem consensus_is_tree {I : Type*} [Nonempty I] (P : I → Family α)
    (hP : ∀ i, IsTree (P i)) : IsTree (consensus P) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := no_invented_cluster P h
    exact (hP i).empty_absent hi
  · exact unanimous_cluster P _ (fun i => (hP i).full_present)
  · intro x
    exact unanimous_cluster P _ (fun i => (hP i).singleton_present x)
  · intro A hA B hB
    rcases hA with hA | ⟨hsA, ⟨i, hi⟩, hcA⟩
    · obtain ⟨i, hi⟩ := no_invented_cluster P hB
      exact (hP i).laminar A (hA i) B hi
    · rcases hB with hB | ⟨hsB, _, hcB⟩
      · exact (hP i).laminar A hi B (hB i)
      · exact small_compatible_laminar hsA hsB
          (tree_splits_compatible (hP i) (hcA i) (hcB i))

theorem mem_consensus_small {I : Type*} [Nonempty I] (P : I → Family α)
    {A : Finset α} (hsmall : Small A) :
    A ∈ consensus P ↔ (∃ i, A ∈ P i) ∧ ∀ i, CutSupport (P i) A := by
  constructor
  · intro h
    exact ⟨no_invented_cluster P h, cluster_has_common_cut P h⟩
  · rintro ⟨hseen, hcommon⟩
    exact Or.inr ⟨hsmall, hseen, hcommon⟩

theorem mem_consensus_large {I : Type*} (P : I → Family α)
    {A : Finset α} (hlarge : ¬Small A) :
    A ∈ consensus P ↔ ∀ i, A ∈ P i := by
  simp only [mem_consensus, Selected, hlarge, false_and, or_false]

end SplitConsensus
