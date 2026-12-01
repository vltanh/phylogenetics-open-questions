import GoodForest.Binary

namespace GoodForest
open SimpleGraph

variable {V I : Type*} [DecidableEq I]

theorem label_for_edge (a b : I → V) (B : Finset I) {e : Sym2 V}
    (he : e ∈ (linkGraph (⊥ : SimpleGraph V) a b B).edgeSet) :
    ∃ i ∈ B, e = s(a i, b i) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change False ∨ (x ≠ y ∧ ∃ i ∈ B,
      (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i)) at he
    rcases he with he | ⟨_, i, hi, hxy⟩
    · exact False.elim he
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, hi, rfl⟩
      · exact ⟨i, hi, Sym2.eq_swap⟩

theorem label_graph_mono (a b : I → V) {A B : Finset I} (hAB : A ⊆ B) :
    linkGraph (⊥ : SimpleGraph V) a b A ≤ linkGraph ⊥ a b B := by
  intro x y hxy
  rcases hxy with h | ⟨hne, i, hi, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hne, i, hAB hi, h⟩

/-- Every tree in a labelled quotient graph can be represented by distinct original labels. -/
theorem tree_label_representatives [Fintype V] (a b : I → V) (B : Finset I)
    {T : SimpleGraph V} (hTB : T ≤ linkGraph ⊥ a b B) (hT : T.IsTree) :
    ∃ A : Finset I, A ⊆ B ∧ linkGraph (⊥ : SimpleGraph V) a b A = T ∧
      A.card + 1 = Fintype.card V := by
  classical
  have labels : ∀ e : T.edgeFinset, ∃ i ∈ B, e.val = s(a i, b i) := by
    intro e
    apply label_for_edge a b B
    exact (SimpleGraph.edgeSet_mono hTB) (SimpleGraph.mem_edgeFinset.mp e.property)
  choose f hf hfe using labels
  have hfi : Function.Injective f := by
    intro e d hed
    apply Subtype.ext
    rw [hfe e, hfe d, hed]
  let A : Finset I := Finset.univ.image f
  have hAB : A ⊆ B := by
    intro i hi
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi
    exact hf e
  have hAT : linkGraph (⊥ : SimpleGraph V) a b A = T := by
    apply SimpleGraph.edgeSet_injective
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, hei⟩ := label_for_edge a b A he
      obtain ⟨d, _, hdi⟩ := Finset.mem_image.mp hi
      have hd : d.val ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp d.property
      have hed : e = d.val := by
        rw [hei, hfe d, hdi]
      exact hed.symm ▸ hd
    · intro he
      have he' : e ∈ T.edgeFinset := by simpa using he
      let d : T.edgeFinset := ⟨e, he'⟩
      have hmem : f d ∈ A := Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
      have heq : e = s(a (f d), b (f d)) := hfe d
      have hab : T.Adj (a (f d)) (b (f d)) := by
        simpa only [heq, SimpleGraph.mem_edgeSet] using he
      have hne : a (f d) ≠ b (f d) := by
        intro heq'
        rw [heq'] at hab
        exact T.loopless.irrefl _ hab
      rw [heq]
      exact Or.inr ⟨hne, f d, hmem, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨A, hAB, hAT, ?_⟩
  have hcard : A.card = T.edgeFinset.card := by
    simpa [A] using Finset.card_image_of_injective (Finset.univ : Finset T.edgeFinset) hfi
  rw [hcard]
  exact hT.card_edgeFinset

/-- Connected labelled quotients need at least c-1 distinct labels. -/
theorem quotient_connector_lower_bound [Fintype V] (a b : I → V) (B : Finset I)
    (hB : (linkGraph (⊥ : SimpleGraph V) a b B).Connected) :
    Fintype.card V ≤ B.card + 1 := by
  classical
  obtain ⟨T, hTB, hT⟩ := hB.exists_isTree_le
  obtain ⟨A, hAB, _, hcard⟩ := tree_label_representatives a b B hTB hT
  rw [← hcard]
  exact Nat.add_le_add_right (Finset.card_le_card hAB) 1

/-- A connector can always be pruned to exactly c-1 labels without increasing nonnegative cost. -/
theorem quotient_prune_with_cost [Fintype V] (a b : I → V) (B : Finset I)
    (hB : (linkGraph (⊥ : SimpleGraph V) a b B).Connected) (w : I → ℕ) :
    ∃ A : Finset I, A ⊆ B ∧ (linkGraph (⊥ : SimpleGraph V) a b A).IsTree ∧
      A.card + 1 = Fintype.card V ∧ (∑ i ∈ A, w i) ≤ ∑ i ∈ B, w i := by
  classical
  obtain ⟨T, hTB, hT⟩ := hB.exists_isTree_le
  obtain ⟨A, hAB, hAT, hcard⟩ := tree_label_representatives a b B hTB hT
  refine ⟨A, hAB, hAT.symm ▸ hT, hcard, ?_⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB (fun _ _ _ => Nat.zero_le _)

end GoodForest
