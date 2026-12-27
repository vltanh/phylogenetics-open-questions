module

public import NearStack.ReduceArc

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N K : Network} {D : Finset ℤ} {a b c p q r g u v w x y z : ℤ}

namespace Cut

lemma in_eq (hN : N.Normal) (hc : Cut N D b) (hy : y ∉ D) :
    (compact N D).inDegree y = N.inDegree y := by
  classical
  by_cases h : ∃ u ∈ D, rel N.arcs u y
  · obtain ⟨u,hu,e⟩ := h
    obtain ⟨iu,iy,front,_⟩ := hc.front hu hy e
    obtain ⟨x,f⟩ := predecessor hN (tail_node e) (by
      intro h
      exact hc.keep (h ▸ hu))
    rw [iy]
    refine card_eq_one.mpr ⟨(x,y),?_⟩
    ext ⟨t,w⟩
    simp only [mem_filter,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨k,rfl⟩
      refine ⟨?_,rfl⟩
      obtain ⟨ht,_,k⟩ := edge.mp k
      rcases k with k | ⟨v,_,g,j⟩
      · exact (ht (parent_eq iy e k ▸ hu)).elim
      · cases parent_eq iy e j
        exact parent_eq iu g f
    · rintro ⟨rfl,rfl⟩
      exact ⟨edge.mpr ⟨front _ f,hy,.inr ⟨u,hu,f,e⟩⟩,rfl⟩
  unfold Network.inDegree
  congr 1
  ext ⟨t,w⟩
  simp only [mem_filter]
  refine and_congr_left fun hw => ?_
  subst w
  constructor
  · intro e
    rcases (edge.mp e).2.2 with f | ⟨u,hu,_,g⟩
    · exact f
    exact (h ⟨u,hu,g⟩).elim
  exact fun e => edge.mpr ⟨fun ht => h ⟨t,ht,e⟩,hy,.inl e⟩

lemma nodes_eq (hN : N.Normal) (hc : Cut N D b) :
    (compact N D).nodes = N.nodes \ D := by
  ext x
  rw [mem_sdiff]
  constructor
  · intro hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨mem_insert_self _ _,hc.keep⟩
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨⟨u,v⟩,e,rfl⟩ := mem_image.mp hx
      obtain ⟨hu,_,f | ⟨w,_,f,_⟩⟩ := edge.mp e <;> exact ⟨tail_node f,hu⟩
    obtain ⟨⟨u,v⟩,e,rfl⟩ := mem_image.mp hx
    obtain ⟨_,hv,f | ⟨w,_,_,f⟩⟩ := edge.mp e <;> exact ⟨head_node f,hv⟩
  · rintro ⟨hx,hx'⟩
    by_cases hr : x = N.root
    · exact mem_insert.mpr (.inl hr)
    obtain ⟨u,e⟩ := predecessor hN hx hr
    have hp := in_pos e
    rw [← in_eq hN hc hx'] at hp
    obtain ⟨⟨v,w⟩,f'⟩ := card_pos.mp hp
    obtain ⟨f,rfl : w = x⟩ := mem_filter.mp f'
    exact head_node f

lemma leaves_eq (hN : N.Normal) (hc : Cut N D b) :
    (compact N D).leaves = N.leaves.erase b := by
  ext x
  rw [Network.leaves,mem_filter,nodes_eq hN hc,mem_sdiff,mem_erase]
  constructor
  · rintro ⟨⟨hx,hd⟩,hout⟩
    have hl : x ∈ N.leaves := mem_filter.mpr ⟨hx,(hc.out_eq hd).symm.trans hout⟩
    exact ⟨mt (hc.labels x hl).mpr hd,hl⟩
  rintro ⟨hne,hl⟩
  have hd := mt (hc.labels x hl).mp hne
  exact ⟨⟨(mem_filter.mp hl).1,hd⟩,(hc.out_eq hd).trans (mem_filter.mp hl).2⟩

lemma child_eq (hN : N.Normal) (hc : Cut N D b) (hx : x ∉ D) :
    (compact N D).ReticChild x ↔ N.ReticChild x := by
  constructor
  · rintro ⟨y,hr,e⟩
    obtain ⟨_,hy,f⟩ := edge.mp e
    have hi := (in_eq hN hc hy).symm.trans (mem_filter.mp hr).2
    rcases f with f | ⟨u,hu,_,g⟩
    · exact ⟨y,mem_filter.mpr ⟨head_node f,hi⟩,f⟩
    have := (hc.front hu hy g).2.1
    omega
  rintro ⟨y,hr,e⟩
  have hi := (mem_filter.mp hr).2
  have hy : y ∉ D := by
    intro hd
    obtain ⟨u,hu,g⟩ := hc.next hx e hd
    have := (hc.front hd hu g).1
    omega
  have f := (edge (N:=N) (D:=D) (x:=x) (y:=y)).mpr ⟨hx,hy,.inl e⟩
  exact ⟨y,mem_filter.mpr ⟨head_node f,(in_eq hN hc hy).trans hi⟩,f⟩

end Cut

end NearStackProof
