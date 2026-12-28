module

public import RareLandscape.NNIDifference

@[expose] public noncomputable section

open RareLandscape Finset Filter
open scoped Topology

namespace RareLandscapeProof

variable {S X V : Type*} [DecidableEq V]

variable {T U : Tree X V} {a b x y : V}

lemma switch_ab (h : Switch T U a b x y) : U.shape.Adj a b := by
  have h' := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at h'
  rw [h.swap.2]
  exact .inl ⟨h.ab,by unfold Undirected; tauto,by unfold Undirected; tauto⟩

lemma switch_b_internal (h : Switch T U a b x y) : b ∉ Set.range U.leaf := by
  have h' := h.distinct
  have hax : a ≠ x := by simp at h'; tauto
  rintro ⟨q,hq⟩
  have hl := U.leaf_degree q
  rw [hq] at hl
  have g : U.shape.Adj b x := (h.swap.2 _ _).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  have : (U.shape.neighborSet b).Finite := Set.finite_of_ncard_ne_zero (by omega)
  exact hax ((Set.ncard_le_one_iff this).mp hl.le (switch_ab h).symm g)

lemma true_flip (T : Tree X V) (e : V × V) (he : e ∈ T.arcs)
    (C : V → Bool) (ha : C e.1 = false) (hb : C e.2 = true)
    (hc : ∀ f ∈ T.arcs.erase e, C f.1 = C f.2) : flipEdges T C = {unarc e} := by
  unfold flipEdges
  have heq : (T.arcs.filter fun f => C f.1 ≠ C f.2) = {e} := by
    ext f
    by_cases h : f = e
    · simp [h,ha,hb,he]
    simp only [mem_filter,mem_singleton]
    exact ⟨fun ⟨hf,hn⟩ => False.elim (hn (hc f (mem_erase.mpr ⟨h,hf⟩))),
      fun he' => False.elim (h he')⟩
  rw [heq,image_singleton]

lemma switch_three (h : Switch T U a b x y) (C : V → Bool)
    (hc : flipEdges T C = {s(a,b)}) :
    flipEdges U C = {s(a,b),s(a,y),s(b,x)} := by
  have hab : C a ≠ C b := ((mem_flip T C a b).mp (by simp [hc])).2
  have hd := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd
  have hx : C a = C x := by
    by_contra hn
    have hp := (mem_flip T C a x).mpr ⟨h.ax,hn⟩
    rw [hc,mem_singleton] at hp
    rcases Sym2.eq_iff.mp hp with ⟨_,rfl⟩|⟨rfl,_⟩ <;> simp at hd
  have hy : C b = C y := by
    by_contra hn
    have hp := (mem_flip T C b y).mpr ⟨h.by',hn⟩
    rw [hc,mem_singleton] at hp
    rcases Sym2.eq_iff.mp hp with ⟨rfl,_⟩|⟨_,rfl⟩ <;> simp at hd
  apply Subset.antisymm
  · intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro hf
      obtain ⟨hu,hn⟩ := (mem_flip U C u v).mp hf
      rw [h.swap.2] at hu
      rcases hu with ⟨hu,_⟩|hg|hg
      · exact mem_insert.mpr (.inl (mem_singleton.mp (hc ▸ (mem_flip T C u v).mpr ⟨hu,hn⟩)))
      · exact mem_insert_of_mem (mem_insert.mpr (.inl (Sym2.eq_iff.mpr hg)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (Sym2.eq_iff.mpr hg)))
  · simp only [insert_subset_iff,singleton_subset_iff,mem_flip]
    exact ⟨⟨switch_ab h,hab⟩,⟨(h.swap.2 _ _).mpr (.inr (.inl (.inl ⟨rfl,rfl⟩))),
      hy ▸ hab⟩,⟨(h.swap.2 _ _).mpr (.inr (.inr (.inl ⟨rfl,rfl⟩))),
      hx ▸ Ne.symm hab⟩⟩

lemma central_equal [Fintype V] (h : Switch T U a b x y) (C η : V → Bool)
    (hc : flipEdges T C = {s(a,b)}) (hl : ∀ i, η (U.leaf i) = C (U.leaf i))
    (hη : numFlips U η ≤ 2) : η a = η b := by
  by_contra hn
  have hd := h.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or] at hd
  have he := switch_three h C hc
  refine triple_not_two U η C hl (f := s(a,b)) (g := s(a,y)) (k := s(b,x))
    (by simp [he]) (by simp [he]) (by simp [he]) ?_ ?_ ?_ he.subset
    ((mem_flip _ _ _ _).mpr ⟨switch_ab h,hn⟩) hη
  · intro eq
    rcases Sym2.eq_iff.mp eq with ⟨_,rfl⟩|⟨rfl,_⟩ <;> simp at hd
  · intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp at hd
  · intro v
    simp only [Sym2.mem_iff]
    grind

end RareLandscapeProof
