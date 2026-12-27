module

public import NearStack.ReduceDefs

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N K : Network} {D : Finset ℤ} {a b c p q r g u v w x y z : ℤ}

namespace Cut

noncomputable def compact (N : Network) (D : Finset ℤ) : Network := by
  classical
  exact ⟨N.root, (N.nodes ×ˢ N.nodes).filter fun e => e.1 ∉ D ∧ e.2 ∉ D ∧
    (rel N.arcs e.1 e.2 ∨ ∃ u ∈ D, rel N.arcs e.1 u ∧ rel N.arcs u e.2)⟩

lemma edge : rel (compact N D).arcs x y ↔ x ∉ D ∧ y ∉ D ∧
    (rel N.arcs x y ∨ ∃ u ∈ D, rel N.arcs x u ∧ rel N.arcs u y) := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_product.mpr ?_,h⟩⟩
  rcases h.2.2 with e | ⟨u,_,e,f⟩
  · exact ⟨tail_node e,head_node e⟩
  · exact ⟨tail_node e,head_node f⟩

def step (N : Network) (D : Finset ℤ) (u y : ℤ) :=
  y ∉ D ∧ (u = y ∨ u ∈ D ∧ rel N.arcs u y)

lemma first (hc : Cut N D b) (e : rel N.arcs x u) (k : step N D u y)
    (f : rel N.arcs x v) (l : step N D v y) : u = v := by
  rcases k with ⟨hy,rfl | ⟨hu,k⟩⟩ <;> rcases l with ⟨_,rfl | ⟨hv,l⟩⟩
  · rfl
  · have H := hc.front hv hy l
    exact (H.2.2.1 x f (parent_eq H.2.1 l e ▸ hv)).elim
  · have H := hc.front hu hy k
    exact (H.2.2.1 x e (parent_eq H.2.1 k f ▸ hu)).elim
  · exact parent_eq (hc.front hu hy k).2.1 k l

lemma last_eq (hc : Cut N D b) (k : step N D u y) (l : step N D u z) : y = z := by
  rcases k with ⟨hy,rfl | ⟨hu,k⟩⟩ <;> rcases l with ⟨hz,rfl | ⟨hv,l⟩⟩
  · rfl
  · exact (hy hv).elim
  · exact (hz hu).elim
  · exact (hc.front hu hy k).2.2.2.1 _ hz l

lemma out_eq (hc : Cut N D b) (hx : x ∉ D) :
    (compact N D).outDegree x = N.outDegree x := by
  classical
  have chooseY (u : ℤ) (e : rel N.arcs x u) : ∃ y, step N D u y := by
    by_cases hu : u ∈ D
    · obtain ⟨y,hy,f⟩ := hc.next hx e hu
      exact ⟨y,hy,.inr ⟨hu,f⟩⟩
    exact ⟨u,hu,.inl rfl⟩
  choose Y hY using chooseY
  symm
  refine card_bij (fun e h => (x,Y e.2 (by
    obtain ⟨he,hx'⟩ := mem_filter.mp h
    rw [←hx']
    exact (Prod.mk.eta (p:=e)) ▸ he))) ?_ ?_ ?_
  · rintro ⟨t,u⟩ h
    obtain ⟨e,rfl : t = x⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨edge.mpr ⟨hx,(hY u e).1,?_⟩,rfl⟩
    rcases (hY u e).2 with k | ⟨hu,k⟩
    · exact .inl (k ▸ e)
    · exact .inr ⟨u,hu,e,k⟩
  · rintro ⟨t,u⟩ h ⟨s,v⟩ k he
    obtain ⟨e,rfl : t = x⟩ := mem_filter.mp h
    obtain ⟨f,rfl : s = t⟩ := mem_filter.mp k
    have he' : Y u e = Y v f := congrArg Prod.snd he
    exact Prod.ext rfl (hc.first e (hY u e) f (he'.symm ▸ hY v f))
  · rintro ⟨t,y⟩ h
    obtain ⟨e,rfl : t = x⟩ := mem_filter.mp h
    obtain ⟨_,hy,f⟩ := edge.mp e
    rcases f with f | ⟨u,hu,f,g⟩
    · exact ⟨(t,y),mem_filter.mpr ⟨f,rfl⟩,Prod.ext rfl (hc.last_eq (hY y f) ⟨hy,.inl rfl⟩)⟩
    · exact ⟨(t,u),mem_filter.mpr ⟨f,rfl⟩,Prod.ext rfl (hc.last_eq (hY u f) ⟨hy,.inr ⟨hu,g⟩⟩)⟩

end Cut
end NearStackProof
