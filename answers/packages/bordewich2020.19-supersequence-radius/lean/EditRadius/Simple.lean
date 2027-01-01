module

public import EditRadius.Discard

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Theorem C** (`ext:hard`). Number of unordered position pairs tested in the edge rows. -/
theorem pair_count (k : ℕ) : (pairsOf k).card = k.choose 2 := by
  induction k with
  | zero => simp [pairsOf]
  | succ k ih =>
    let last := (range k).image fun i => (i,k)
    have size : last.card = k := by
      unfold last
      rw [card_image_of_injOn _]
      · exact card_range _
      · intro i _ j _ e
        exact (Prod.mk.inj e).1
    have atLast (i j : ℕ) : (i,j) ∈ last ↔ i < k ∧ j = k := by
      simp [last,eq_comm]
    have eq : pairsOf (k+1) = last ∪ pairsOf k := by
      ext ⟨i,j⟩
      rw [pairs_mem,mem_union,atLast,pairs_mem]
      omega
    have dis : Disjoint last (pairsOf k) := by
      rw [disjoint_left]
      rintro ⟨i,j⟩ h g
      rw [atLast] at h
      rw [pairs_mem] at g
      omega
    rw [eq,card_union_of_disjoint dis,size,ih,Nat.choose_succ_succ,Nat.choose_one_right]

/-- **Theorem C** (`ext:hard`). Successful ordered selections are equivalent to cliques for symmetric loopless graphs. -/
theorem clique_iff (k : ℕ) (V : Finset ℕ) (G : Edges)
    (symm : ∀ i j, (i,j) ∈ G → (j,i) ∈ G)
    (irref : ∀ i, (i,i) ∉ G) :
    picked k V G ↔
      ∃ S ⊆ V, S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (i,j) ∈ G := by
  constructor
  · rintro ⟨f,hf,adj⟩
    have step (i) (hi : i < k) (j) (hj : j < k) (hne : i ≠ j) :
        (f i,f j) ∈ G := by
      rcases lt_or_gt_of_ne hne with lt|gt
      · exact adj _ _ lt hj
      · exact symm _ _ (adj _ _ gt hi)
    have inj : Set.InjOn f ↑(range k) := by
      intro i hi j hj e
      by_contra ne
      exact irref (f j) (e ▸ step i (mem_range.mp hi) j (mem_range.mp hj) ne)
    refine ⟨(range k).image f,?_,(card_image_of_injOn inj).trans (card_range _),?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact hf _ (mem_range.mp hi)
    · intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact step i (mem_range.mp hi) j (mem_range.mp hj) (ne ∘ congrArg f)
  rintro ⟨S,sub,h,edges⟩
  let y := (equivFinOfCardEq h).symm
  let f := fun i => if hi : i < k then (y ⟨i,hi⟩).val else 0
  have hs (i) (hi : i < k) : f i ∈ S := by
    simpa only [f,dite_eq_left hi] using (y ⟨i,hi⟩).property
  refine ⟨f,fun i hi => sub (hs i hi),fun i j hij hj =>
    edges _ (hs i (hij.trans hj)) _ (hs j hj) ?_⟩
  intro e
  simp only [f,dite_eq_left (hij.trans hj),dite_eq_left hj] at e
  exact hij.ne (congrArg Fin.val (y.injective (Subtype.ext e)))

end EditRadius
