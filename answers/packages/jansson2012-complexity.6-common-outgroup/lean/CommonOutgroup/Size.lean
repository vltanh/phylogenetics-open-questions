module

public import CommonOutgroup.Reduction

@[expose] public section
namespace CommonOutgroup

noncomputable section

open Finset

open scoped Classical
variable {V C : Type*} {a r : ℕ} [Fintype V] [Fintype C]

theorem demands_sparse (G : Graph V C) (a r : ℕ)
    (hs : r * Fintype.card C * (Fintype.card V + 1) ^ 2 ≤ a) :
    (demands G a r).card ≤ 3 * a := by
  let X : Finset (Fin a) := univ
  let Y : Finset (Fin r × C × Option V × Option V) := univ
  let f : Fin a → Triple (Parts V C a r) := fun b => (none, anchor b, node (some G.terminal))
  let g : Fin a → Triple (Parts V C a r) := fun b => (anchor b, none, node (some G.terminal))
  let h : Fin r × C × Option V × Option V → Triple (Parts V C a r) :=
    fun p => (node p.2.2.1, node p.2.2.2, marker p.2.1 p.1)
  have sub : demands G a r ⊆ X.image f ∪ X.image g ∪ Y.image h := by
    intro t ht
    rcases (mem_filter.mp ht).2 with ⟨x, rfl | rfl⟩ | ⟨j,u,v,i,_,rfl⟩
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image.mpr ⟨x,mem_univ _,rfl⟩))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨x,mem_univ _,rfl⟩))))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨(i,j,u,v),mem_univ _,rfl⟩))
  have half : (X.image f ∪ X.image g).card ≤ X.card + X.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hc : (demands G a r).card ≤ X.card + X.card + Y.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add half card_image_le))
  simp [X,Y] at hc
  rw [sq, mul_assoc] at hs
  omega

theorem demands_cover (G : Graph V C) (a r : ℕ)
    (hv : ∀ u, ∃ j v, G.edge j u v) (hc : ∀ j, ∃ u v, G.edge j u v)
    (hr : 0 < r) (x : Leaf V C a r) :
    ∃ t ∈ demands G a r, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
  have hnode (u : Option V) : ∃ t ∈ demands G a r, node u = t.1 := by
    obtain ⟨j,v,he⟩ := hv u
    let i : Fin r := ⟨0,hr⟩
    exact ⟨(node u,node v,marker j i),mem_filter.mpr
      ⟨mem_univ _,.inr ⟨j,u,v,i,he,rfl⟩⟩,rfl⟩
  rcases x with _ | (b | v | ⟨j,i⟩)
  · obtain ⟨t,ht,e⟩ := hnode none
    exact ⟨t,ht,.inl e⟩
  · exact ⟨(none, anchor b, node (some G.terminal)),mem_filter.mpr
      ⟨mem_univ _,.inl ⟨b,.inl rfl⟩⟩,.inr (.inl rfl)⟩
  · obtain ⟨t,ht,e⟩ := hnode (some v)
    exact ⟨t,ht,.inl e⟩
  · obtain ⟨u,v,he⟩ := hc j
    exact ⟨(node u,node v,marker j i),mem_filter.mpr
      ⟨mem_univ _,.inr ⟨j,u,v,i,he,rfl⟩⟩,.inr (.inr rfl)⟩

end

end CommonOutgroup
