module

public import ReticulateTargets.GridPlays

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B T X Y Z W U V K : Network} {x y z : ℕ} {S I J O L : List Pair}
    {m n l : ℕ}

namespace Triple
variable (d : Triple B x X y Y z Z) (p : Table B x y z)
    (a : Portfolio X m) (b : Portfolio Y n) (c : Portfolio Z l)
include d p a b c

lemma rows_left : Pack (triple B x X y Y z Z) false (GridRows m n l) := by
  obtain ⟨A,_,_,P,_,ha,_,_,hp,_,_,_,_,no,_⟩ := p.tests
  let f : GridRows m n l → Fin m := Sum.elim Prod.fst Prod.fst
  let g : GridRows m n l → Fin n := Sum.elim (fun u => u.2.1) (fun _ => ⟨0,b.pos⟩)
  let h : GridRows m n l → Fin l := Sum.elim (fun u => u.2.2) Prod.snd
  let t : GridRows m n l → Network := Sum.elim (fun _ => P) (fun _ => A)
  refine d.pack a b c f g h t ?_ ?_
  · rintro (i|j)
    · exact ⟨hp.1.1,hp.1.large d.ne⟩
    exact ⟨ha.1,ha.large d.xz⟩
  intro O o i j
  cases i <;> cases j <;> intro r q u v w
  · have xi := hp.1.2.1
    have yi := hp.1.2.2
    exact congrArg Sum.inl (Prod.ext (u xi xi) (Prod.ext (v yi yi) (w hp.2 hp.2)))
  · exact (no O o r q).elim
  · exact (no O o q r).elim
  exact congrArg Sum.inr (Prod.ext (u ha.2.1 ha.2.1) (w ha.2.2 ha.2.2))

lemma rows_right : Pack (triple B x X y Y z Z) false (GridRows n m l) := by
  obtain ⟨_,D,_,_,Q,_,hd,_,_,hq,_,_,_,_,no⟩ := p.tests
  let f : GridRows n m l → Fin m := Sum.elim (fun u => u.2.1) (fun _ => ⟨0,a.pos⟩)
  let g : GridRows n m l → Fin n := Sum.elim Prod.fst Prod.fst
  let h : GridRows n m l → Fin l := Sum.elim (fun u => u.2.2) Prod.snd
  let t : GridRows n m l → Network := Sum.elim (fun _ => Q) (fun _ => D)
  refine d.pack a b c f g h t ?_ ?_
  · rintro (i|j)
    · exact ⟨hq.1.1,hq.1.large d.ne⟩
    exact ⟨hd.1,hd.large d.yz⟩
  intro O o i j
  cases i <;> cases j <;> intro r q u v w
  · have xi := hq.1.2.1
    have yi := hq.1.2.2
    exact congrArg Sum.inl (Prod.ext (v yi yi) (Prod.ext (u xi xi) (w hq.2 hq.2)))
  · exact (no O o r q).elim
  · exact (no O o q r).elim
  exact congrArg Sum.inr (Prod.ext (v hd.2.1 hd.2.1) (w hd.2.2 hd.2.2))

lemma edges : Pack (triple B x X y Y z Z) false (Pairs m n l) := by
  obtain ⟨A,D,R,_,_,ha,hd,hr,_,_,ca,cr,cd,_,_⟩ := p.tests
  let f : Pairs m n l → Fin m :=
    Sum.elim Prod.fst (Sum.elim Prod.fst (fun _ => ⟨0,a.pos⟩))
  let g : Pairs m n l → Fin n :=
    Sum.elim Prod.snd (Sum.elim (fun _ => ⟨0,b.pos⟩) Prod.fst)
  let h : Pairs m n l → Fin l :=
    Sum.elim (fun _ => ⟨0,c.pos⟩) (Sum.elim Prod.snd Prod.snd)
  let t : Pairs m n l → Network := Sum.elim (fun _ => R) (Sum.elim (fun _ => A) (fun _ => D))
  refine d.pack a b c f g h t ?_ ?_
  · rintro (i|i|i)
    · exact ⟨hr.1,hr.large d.ne⟩
    · exact ⟨ha.1,ha.large d.xz⟩
    exact ⟨hd.1,hd.large d.yz⟩
  rintro O o (i|i|i) (j|j|j) r q u v w
  · exact congrArg Sum.inl (Prod.ext (u hr.2.1 hr.2.1) (v hr.2.2 hr.2.2))
  · exact (cr O o r q).elim
  · exact (cd O o r q).elim
  · exact (cr O o q r).elim
  · exact congrArg Sum.inr (congrArg Sum.inl
      (Prod.ext (u ha.2.1 ha.2.1) (w ha.2.2 ha.2.2)))
  · exact (ca O o r q).elim
  · exact (cd O o q r).elim
  · exact (ca O o q r).elim
  exact congrArg Sum.inr (congrArg Sum.inr
    (Prod.ext (v hd.2.1 hd.2.1) (w hd.2.2 hd.2.2)))

lemma witnesses : Pack (triple B x X y Y z Z) false (Fin (GridValue m n l)) := by
  by_cases one : l = 1
  · exact (d.edges p a b c).reindex (Fintype.equivFinOfCardEq
      (by simp [Pairs,GridValue,one];omega))
  by_cases thin : m = 1 ∧ n = 1
  · exact (d.edges p a b c).reindex (Fintype.equivFinOfCardEq
      (by simp [Pairs,GridValue,one,thin.1,thin.2];omega))
  rcases le_total n m with h|h
  · exact (d.rows_left p a b c).reindex (Fintype.equivFinOfCardEq
      (by simp [GridRows,GridValue,one,thin,max_eq_left h];ring))
  exact (d.rows_right p a b c).reindex (Fintype.equivFinOfCardEq
    (by simp [GridRows,GridValue,one,thin,max_eq_right h];ring))

lemma survival : Portfolio (triple B x X y Y z Z) (GridValue m n l) := by
  have pos : 0 < GridValue m n l := by
    have := Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos
    unfold GridValue; omega
  obtain ⟨f,t,k⟩ := d.witnesses p a b c
  exact ⟨d.binary,pos,d.plan p a b c,⟨f,t,fun S m i j r q => k _ m i j r.weaker q.weaker⟩⟩

lemma grid : Optimal (triple B x X y Y z Z) false false (GridValue m n l) := by
  obtain ⟨f,t,k⟩ := d.plan p a b c
  have plan : Plan (triple B x X y Y z Z) false (Fin (GridValue m n l)) := by
    refine ⟨f,t,?_⟩
    intro T m
    obtain ⟨i,r⟩ := k T m
    exact ⟨i,r.weaker⟩
  exact tight d.binary plan (d.witnesses p a b c) (by simp) (by simp)
end Triple

end
end ReticulateTargets
