module

public import BlockCover.Joint

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Layers

variable {B X Y : Network} {x y a b m n t : ℕ} {p : Prop}

lemma fork_joint (d : Double B x X y Y) (s : Couple B x y false)
    (u : Primal (tasks X true) a m) (v : Primal (tasks Y true) b n)
    (r : Dual (tasks X true) a m) (l : Dual (tasks Y true) b n)
    (h : 1 < m) (k : 1 < n) :
    Optimal (double B x X y Y) true false (productValue a m b n) := by
  have low (F) (f : Cover (double B x X y Y) F true false) :
      productValue a m b n ≤ F.card := by
    refine (paired d s u v r l).2 _ ⟨f.1,?_⟩
    intro T t
    obtain ⟨S,w,z⟩ := f.2 _ t
    exact ⟨_,w,z.1,by simp⟩
  obtain ⟨F,f,q⟩ := (fork_cover d s (joint u v h k)).upper d.binary
  exact ⟨⟨_,f,(q.trans (size u.1 v.1).le).antisymm (low _ f)⟩,low⟩

lemma triangle_joint (d : Double B x X y Y) (s : Couple B x y true)
    (u : Primal (tasks X true) a m) (v : Primal (tasks Y true) b n)
    (r : Dual (tasks X true) a m) (l : Dual (tasks Y true) b n)
    (h : 1 < m) (k : 1 < n) (a₀ : Exact Y t p) :
    Optimal (double B x X y Y) true false (productValue a m b n + t) := by
  refine min_of d.binary (triangle_cover d s (joint u v h k) a₀.toSupply)
    (by simp only [Fintype.card_sum,Fintype.card_fin,size u.1 v.1]) ?_
  let G := double B x X y Y
  choose O I J o i j dec using fun w : Row G => d.decode w.property
  let A := (tasks X true).via (fun w : Row G => ⟨I w,i w⟩)
  let E := (tasks Y true).via (fun w : Row G => ⟨J w,j w⟩)
  let L := (A.both E).gate (fun w => wins B (O w) = x)
  let R := E.gate (fun w => wins B (O w) = y)
  have ab : (A.both E).Bound (productValue a m b n) False :=
    ⟨(r.via _).cost (l.via _),False.elim⟩
  have e : E.Bound t False := (a₀.lower.via _).weaken False.elim
  have dis : L.Apart R := Requests.gates (fun _ m n => s.ne (m.symm.trans n))
  apply Requests.Bound.cost (p := False)
  apply ((ab.gate _).add (e.gate _) dis).refine
  apply Requests.join
  · obtain ⟨T,f,g,z,c⟩ := s.test
    rintro _ ⟨_,⟨_,⟨_,⟨U,a,rfl⟩,rfl⟩,_,⟨_,⟨V,b,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,d.embed_display f a b,rfl⟩,?_⟩
    intro w q
    obtain ⟨b₀,r,l⟩ := dec w _ _ _ f a b true (Or.inl rfl) q
    exact ⟨c _ (o w) b₀ rfl,r g,l z⟩
  obtain ⟨U,a⟩ := exists_display d.left
  have f := d.top.tip_display s.y_in
  rintro _ ⟨_,⟨_,⟨V,b,rfl⟩,rfl⟩,rfl⟩
  refine ⟨_,⟨_,d.embed_display f a b,rfl⟩,?_⟩
  intro w q
  obtain ⟨b₀,_,l⟩ := dec w _ _ _ f a b true (Or.inl rfl) q
  exact ⟨(reduced_tip _).mp b₀ rfl,l (by simp)⟩

end Layers
end
end BlockCover
