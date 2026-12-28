module

public import BlockCover.Dual
public import BlockCover.TreeChild

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {B X Y : Network} {x y a b m n : ℕ} {c : Bool}

lemma paired (d : Double B x X y Y) (s : Couple B x y c)
    (p : Primal (tasks X true) a m) (q : Primal (tasks Y true) b n)
    (u : Dual (tasks X true) a m) (v : Dual (tasks Y true) b n) :
    Optimal (double B x X y Y) false false (productValue a m b n) := by
  let G := double B x X y Y
  obtain ⟨a₀,f,f',j,h⟩ := p
  obtain ⟨b₀,g,g',k,l⟩ := q
  let run : Pairs a m b n → Row X × Row Y :=
    Sum.elim (fun ij => (f ij.1,g ij.2))
      (Sum.elim (fun x => (f' x.1,k x.2 false false))
        (Sum.elim (fun x => (j x.1 false false,g' x.2))
          (fun p => (j p.1 p.2.2.1 p.2.2.2,k p.2.1 p.2.2.2 p.2.2.1))))
  have all (P) (e : P ∈ tasks X true) (Q) (w : Q ∈ tasks Y true) :
      ∃ i, P (run i).1 ∧ Q (run i).2 := by
    rcases h P e with ⟨⟨i,r⟩,t⟩|⟨i,t⟩ <;> rcases l Q w with ⟨⟨j,z⟩,y⟩|⟨j,y⟩
    · exact ⟨Sum.inl (i,j),r,z⟩
    · rcases t with ⟨i,r⟩|⟨i,u,v,r⟩
      · exact ⟨Sum.inr (Sum.inl (i,j)),r,y _ _⟩
      exact ⟨Sum.inr (Sum.inr (Sum.inr (i,j,u,v))),r,y _ _⟩
    · rcases y with ⟨j,r⟩|⟨j,u,v,r⟩
      · exact ⟨Sum.inr (Sum.inr (Sum.inl (i,j))),t _ _,r⟩
      exact ⟨Sum.inr (Sum.inr (Sum.inr (i,j,v,u))),t _ _,r⟩
    exact ⟨Sum.inr (Sum.inr (Sum.inr (i,j,false,false))),t _ _,y _ _⟩
  refine min_of d.binary ?_ (size a₀ b₀) ?_
  · obtain ⟨O,m,h⟩ := s.play true
    choose S t z using fun i => d.build m (run i).1.property (run i).2.property
    refine ⟨S,t,?_⟩
    intro M e
    obtain ⟨T,U,V,f,g,k,rfl⟩ := d.embed_cases e
    obtain ⟨i,r,l⟩ := all _ ⟨_,g,rfl⟩ _ ⟨_,k,rfl⟩
    exact ⟨i,z i _ _ _ f g k false (h _ f _ (by simp [Fits])) (fun _ => r) (fun _ => l)⟩
  choose O I J o i j dec using fun w : Row G => d.decode w.property
  have bound := (u.via (fun w : Row G => ⟨I w,i w⟩)).cost (v.via (fun w => ⟨J w,j w⟩))
  apply Requests.Bound.cost (p := False)
  apply Requests.Bound.refine (show Requests.Bound _ _ False from ⟨bound,False.elim⟩)
  obtain ⟨T,t,e,f,_⟩ := s.test
  have ne : T.arcs ≠ ∅ := fun r => d.ne ((empty_root r e).symm.trans (empty_root r f))
  rintro _ ⟨_,⟨_,⟨U,a,rfl⟩,rfl⟩,_,⟨_,⟨V,b,rfl⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨_,d.embed_display t a b,rfl⟩,?_⟩
  intro w z
  obtain ⟨_,r,l⟩ := dec w _ _ _ t a b false (Or.inr ne) z
  exact ⟨r e,l f⟩

end Layers
end
end BlockCover
