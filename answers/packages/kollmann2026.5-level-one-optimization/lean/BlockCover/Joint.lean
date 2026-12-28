module

public import BlockCover.Packing

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {B X Y : Network} {x y a b m n t : ℕ} {c : Bool}

def Joint (X Y : Network) (a m b n : ℕ) : Prop :=
  ∃ (run : Pairs a m b n → Row X × Row Y) (left : Pairs a m b n → Bool),
    (∀ P ∈ tasks X true, ∀ Q ∈ tasks Y true, ∃ i, P (run i).1 ∧ Q (run i).2) ∧
    (∀ P ∈ tasks X true, ∃ i, left i = true ∧ P (run i).1) ∧
    (∀ Q ∈ tasks Y true, ∃ i, left i = false ∧ Q (run i).2)

lemma joint (p : Primal (tasks X true) a m) (q : Primal (tasks Y true) b n)
    (z : 1 < m) (w : 1 < n) : Joint X Y a m b n := by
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
  let left : Pairs a m b n → Bool :=
    Sum.elim (fun ij => decide (ij.1.1.val = 0 ↔ ij.2.1.val = 0))
      (Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun p => p.2.2.1)))
  let s : Fin m := ⟨0,by omega⟩
  let t : Fin n := ⟨0,by omega⟩
  refine ⟨run,left,all,?_,?_⟩
  · intro P hp
    rcases h P hp with ⟨⟨i,r⟩,_⟩|⟨i,r⟩
    · let e : Fin b := if i.1.val = 0 then ⟨0,by omega⟩ else ⟨1,b₀⟩
      exact ⟨Sum.inl (i,e,t),by by_cases x : i.1.val = 0 <;> simp [left,e,x],r⟩
    exact ⟨Sum.inr (Sum.inr (Sum.inr (i,t,true,false))),rfl,r _ _⟩
  intro Q hq
  rcases l Q hq with ⟨⟨i,r⟩,_⟩|⟨i,r⟩
  · let e : Fin a := if i.1.val = 0 then ⟨1,a₀⟩ else ⟨0,by omega⟩
    exact ⟨Sum.inl ((e,s),i),by by_cases x : i.1.val = 0 <;> simp [left,e,x],r⟩
  exact ⟨Sum.inr (Sum.inr (Sum.inr (s,i,false,false))),rfl,r _ _⟩

lemma fork_cover (d : Double B x X y Y) (s : Couple B x y false) (p : Joint X Y a m b n) :
    Plan (double B x X y Y) true (Pairs a m b n) := by
  obtain ⟨run,left,all,h,k⟩ := p
  choose O mo ro using s.play
  choose S ms rs using fun i => d.build (mo (left i)) (run i).1.property (run i).2.property
  refine ⟨S,ms,?_⟩
  intro M e
  obtain ⟨T,U,V,f,g,l,rfl⟩ := d.embed_cases e
  have hit (i) (u : left i = true → x ∈ T.leaves) (v : left i = false → y ∈ T.leaves)
      (p : x ∈ T.leaves → Reduced X U (run i).1.val true)
      (q : y ∈ T.leaves → Reduced Y V (run i).2.val true) :=
    rs i _ _ _ f g l true (ro _ _ f _ (fun _ => ⟨u,fun e => ⟨v e,by simp⟩⟩)) p q
  by_cases u : x ∈ T.leaves
  · by_cases v : y ∈ T.leaves
    · obtain ⟨i,r,c⟩ := all _ ⟨_,g,rfl⟩ _ ⟨_,l,rfl⟩
      exact ⟨i,hit i (fun _ => u) (fun _ => v) (fun _ => r) (fun _ => c)⟩
    obtain ⟨i,x,r⟩ := h _ ⟨_,g,rfl⟩
    exact ⟨i,hit i (fun _ => u) (by simp [x]) (fun _ => r) (by simp [v])⟩
  obtain ⟨i,x,r⟩ := k _ ⟨_,l,rfl⟩
  exact ⟨i,hit i (by simp [x]) (fun _ => (s.occupied f).resolve_left u) (by simp [u]) (fun _ => r)⟩

lemma triangle_cover (d : Double B x X y Y) (s : Couple B x y true) (p : Joint X Y a m b n)
    (q : Supply Y t) :
    Plan (double B x X y Y) true (Pairs a m b n ⊕ Fin t) := by
  obtain ⟨run,_,all,_,_⟩ := p
  obtain ⟨r,h,k⟩ := q.plan
  obtain ⟨O,o,g⟩ := s.play true
  obtain ⟨Q,w,e⟩ := s.play false
  choose S ms rs using fun i => d.build o (run i).1.property (run i).2.property
  obtain ⟨U,u⟩ := exists_display d.left
  obtain ⟨V,v⟩ := exists_display d.right
  obtain ⟨i,_,_⟩ := all _ ⟨_,u,rfl⟩ _ ⟨_,v,rfl⟩
  choose L ml rl using fun j => d.build w (run i).1.property (h j)
  refine ⟨Sum.elim S L,?_,?_⟩
  · rintro (i|j)
    · exact ms i
    exact ml j
  intro M m
  obtain ⟨T,U,V,f,a,b,rfl⟩ := d.embed_cases m
  by_cases z : x ∈ T.leaves
  · obtain ⟨j,l,r⟩ := all _ ⟨_,a,rfl⟩ _ ⟨_,b,rfl⟩
    exact ⟨.inl j,rs j _ _ _ f a b true (g _ f _ (by simp [Fits,z])) (fun _ => l) (fun _ => r)⟩
  obtain ⟨j,t⟩ := k _ b
  exact ⟨.inr j,rl j _ _ _ f a b true (e _ f _
    (by simp [Fits,z,(s.occupied f).resolve_left z])) (by simp [z]) (fun _ => t)⟩

end Layers
end
end BlockCover
