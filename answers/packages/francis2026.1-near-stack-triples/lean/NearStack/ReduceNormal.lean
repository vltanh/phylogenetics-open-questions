module

public import NearStack.ReduceDegree

set_option autoImplicit false

@[expose] public section

namespace NearStackProof
open NearStack Relation Finset

variable {N K : Network} {D : Finset ℤ} {a b c p q r g u v w x y z : ℤ}

namespace Cut

lemma lift_path {A B : Finset Arc} (h : ∀ x y, rel A x y → TransGen (rel B) x y)
    (t : TransGen (rel A) x y) : TransGen (rel B) x y := by
  induction t with
  | single e => exact h _ _ e
  | tail _ e ih => exact ih.trans (h _ _ e)

lemma cycle_free (hN : N.Normal) (x : ℤ) : ¬ TransGen (rel (compact N D).arcs) x x := by
  intro h
  refine hN.2.2.1 _ (lift_path ?_ h)
  intro u v e
  rcases (edge.mp e).2.2 with f | ⟨w,_,f,g⟩
  · exact .single f
  exact (TransGen.single f).tail g

lemma no_short (hN : N.Normal) (hc : Cut N D b)
    (e : rel (compact N D).arcs x y) :
    ¬ TransGen (rel ((compact N D).arcs.erase (x,y))) x y := by
  intro t
  obtain ⟨hx,hy,f | ⟨w,hw,_,g⟩⟩ := edge.mp e
  · refine hN.2.2.2.2.2 _ f (lift_path ?_ t)
    intro u v k
    obtain ⟨hne,k'⟩ := mem_erase.mp k
    rcases (edge.mp k').2.2 with m | ⟨i,hi,m,n⟩
    · exact .single (mem_erase.mpr ⟨hne,m⟩)
    have h1 : (u,i) ≠ (x,y) := by
      intro h
      exact hy ((show i = y from congrArg Prod.snd h) ▸ hi)
    have h2 : (i,v) ≠ (x,y) := by
      intro h
      exact hx ((show i = x from congrArg Prod.fst h) ▸ hi)
    exact (TransGen.single (mem_erase.mpr ⟨h1,m⟩)).tail (mem_erase.mpr ⟨h2,n⟩)
  · have yi := (in_eq hN hc hy).trans (hc.front hw hy g).2.1
    obtain ⟨z,_,k⟩ := t.to_reflTransGen.cases_tail.resolve_left (by
      intro he
      subst y
      exact cycle_free (D:=D) hN x (.single e))
    obtain ⟨hne,k'⟩ := mem_erase.mp k
    exact hne (Prod.ext (parent_eq yi k' e) rfl)

lemma is_normal (hN : N.Normal) (hc : Cut N D b) : (compact N D).Normal := by
  refine ⟨(in_eq hN hc hc.keep).trans hN.1,?_,cycle_free hN,?_,?_,?_⟩
  · rcases hN.2.1 with h | h
    · exact .inl ((hc.out_eq hc.keep).trans h)
    right
    change _ = {N.root}
    rw [nodes_eq hN hc,h]
    ext x
    simp only [mem_sdiff,mem_singleton]
    exact ⟨And.left,fun he => ⟨he,he ▸ hc.keep⟩⟩
  · intro v hv hn
    rw [nodes_eq hN hc] at hv
    obtain ⟨hm,hd⟩ := mem_sdiff.mp hv
    rw [in_eq hN hc hd,hc.out_eq hd]
    exact hN.2.2.2.1 v hm hn
  · intro x hx hout
    rw [nodes_eq hN hc] at hx
    obtain ⟨hm,hd⟩ := mem_sdiff.mp hx
    rw [hc.out_eq hd] at hout
    obtain ⟨u,e,i⟩ := hN.2.2.2.2.1 x hm hout
    by_cases hu : u ∈ D
    · obtain ⟨y,hy,f⟩ := hc.next hd e hu
      exact ⟨y,edge.mpr ⟨hd,hy,.inr ⟨u,hu,e,f⟩⟩,(in_eq hN hc hy).trans (hc.front hu hy f).2.1⟩
    exact ⟨u,edge.mpr ⟨hd,hu,.inl e⟩,(in_eq hN hc hu).trans i⟩
  · rintro ⟨u,v⟩ e
    exact no_short hN hc e

lemma retic_edge (hN : N.Normal) (hc : Cut N D b) (e : rel (compact N D).arcs x y)
    (hr : y ∈ (compact N D).retics) : rel N.arcs x y ∧ y ∈ N.retics := by
  obtain ⟨_,hy,k⟩ := edge.mp e
  have i := (in_eq hN hc hy).symm.trans (mem_filter.mp hr).2
  rcases k with k | ⟨u,hu,_,f⟩
  · exact ⟨k,mem_filter.mpr ⟨head_node k,i⟩⟩
  have := (hc.front hu hy f).2.1
  omega

lemma trim (hN : N.Normal) (hs : N.NoNearSiblings) (hc : Cut N D b) :
    Trim N (compact N D) D b := by
  refine ⟨nodes_eq hN hc,leaves_eq hN hc,fun _ _ => edge,fun _ => in_eq hN hc,
    fun _ => child_eq hN hc,is_normal hN hc,?_,rfl⟩
  intro p q u v hne ip op iq oq hu hv eu ep ev
  obtain ⟨k,hu'⟩ := retic_edge hN hc eu hu
  obtain ⟨l,hv'⟩ := retic_edge hN hc ev hv
  obtain ⟨hp,hq,m | ⟨w,hw,_,f⟩⟩ := edge.mp ep
  · rw [in_eq hN hc hp] at ip
    rw [hc.out_eq hp] at op
    rw [in_eq hN hc hq] at iq
    rw [hc.out_eq hq] at oq
    exact hs p q u v hne ip op iq oq hu' hv' k m l
  exact (hc.front hw hq f).2.2.2.2 ⟨v,hv',l⟩

end Cut

end NearStackProof
