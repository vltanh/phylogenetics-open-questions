module

public import SparseMasn.Frontier

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section

namespace SparseMasn

variable {n v w : ℕ} {N : Network n v}


variable {M : Network n w} {G : Grammar n v} {H : Grammar n w}
    {u a b : State v} {z c d : State w} {T U : Tree n} {i : Fin n}


variable {B : Finset (Fin v)} {C : Finset (Fin w)} {x y : State v}
    {r q : State w} {D : ℕ}


theorem Local.refl (m : u.1 ∉ B) : Local G B u u := ⟨.refl _,m⟩

theorem Local.edge (e : G.Edge u a) (p : u.1 ∉ B) (q : a.1 ∉ B) :
    Local G B u a := ⟨.edge ⟨p,e⟩,q⟩

theorem Local.start (l : Local G B u a) : u.1 ∉ B :=
  l.1.first.elim (fun e => e.symm ▸ l.2) (fun ⟨_,e,_⟩ => e.1)

theorem Local.down (l : Local G B u a) : Reaches G.Edge u a :=
  l.1.map id (fun e => e.2)

theorem Local.trans (l : Local G B u a) (m : Local G B a b) : Local G B u b :=
  ⟨l.1.trans m.1,m.2⟩

theorem Local.exit (l : Local G B u a) (m : Exit G B a b) : Exit G B u b :=
  ⟨l.1.trans m.1,m.2⟩

theorem Local.label (l : Local G B u a) (e : LocalLabel G B a i) : LocalLabel G B u i := by
  obtain ⟨x,t,k⟩ := e
  exact ⟨_,l.trans t,k⟩

theorem Exit.edge (f : Exit G B a x) (p : u.1 ∉ B) (e : G.Edge u a) : Exit G B u x :=
  ⟨(Reaches.edge (show OpenArc G B u a from ⟨p,e⟩)).trans f.1,f.2⟩

theorem Exit.down (f : Exit G B u x) : Reaches G.Edge u x :=
  f.1.map id (fun e => e.2)

theorem Exit.first (f : Exit N.states B u x) : N.First B u.1 x.1 :=
  ⟨f.1.map Prod.fst (fun e => ⟨e.1,(Network.move_iff.mp e.2).2.2.1⟩),f.2⟩

theorem Sealed.unmarked (s : Sealed G B u) : u.1 ∉ B := fun k => s u ⟨.refl _,k⟩

theorem Sealed.child (s : Sealed G B u) (e : G.Edge u a) : Sealed G B a :=
  fun _ h => s _ (h.edge s.unmarked e)

theorem Sealed.localBelow (s : Sealed G B u) (l : Local G B u a) : Sealed G B a :=
  fun _ h => s _ (l.exit h)

theorem Apart.swap (p : Apart G B H C u z) : Apart H C G B z u :=
  fun i e f => p i f e

theorem Apart.below_pair (p : Apart G B H C u z) (l : Local G B u a) (m : Local H C z c) :
    Apart G B H C a c := fun i f g => p i (l.label f) (m.label g)

theorem state_area (p : Reaches N.states.Edge u a) : N.area a ⊆ N.area u :=
  p.induct (P := fun b => N.area a ⊆ N.area b) (Set.Subset.refl _)
    (fun e h => h.trans (Network.move_iff.mp e).2.2.2)

theorem state_pair (p : Fork N.states u a b) : N.Pair u a b :=
  p.elim (fun e => Network.pair_iff.mp e) (fun e => (Network.pair_iff.mp e).swap)

theorem partition_linear (d : N.Valid) (lev : N.BlockLevelOne) (part : N.Partition D B) :
    Linear N.states B := by
  intro u a b k f
  by_contra bad
  unfold Sealed at bad
  push Not at bad
  obtain ⟨⟨x,hx⟩,y,hy⟩ := bad
  have e := state_pair f
  have eq := part.unique (hx.edge k (Network.move_iff.mpr e.1)).first
    (hy.edge k (Network.move_iff.mpr e.2.1)).first
  exact Set.disjoint_left.mp e.2.2.2 (state_area hx.down (Network.area_self d lev x))
    (eq.symm ▸ state_area hy.down (Network.area_self d lev y))

theorem boundary_limit (part : N.Partition D B) (u : State v) :
    #(boundary N.states B u) ≤ 2 := by
  by_cases e : ∃ x, Exit N.states B u x
  · obtain ⟨x,f⟩ := e
    have su : boundary N.states B u ⊆ ({x.1} : Finset _) ×ˢ (univ : Finset Bool) :=
      fun _ h => mem_product.mpr ⟨mem_singleton.mpr
        (part.unique (mem_filter.mp h).2.first f.first),mem_univ _⟩
    exact le_trans (card_le_card su) (by simp)
  · have t : boundary N.states B u = ∅ :=
      eq_empty_of_forall_notMem (fun _ h => e ⟨_,(mem_filter.mp h).2⟩)
    simp [t]

theorem Local.near (l : Local N.states B u x) : u.1 ∈ N.nearby B x.1 := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have t := l.1.induct (P := fun z => z.1 ∉ B ∧
      Reaches (N.LocalEdge B) z.1 x.1) ⟨l.2,.refl _⟩ (fun e ih =>
    ⟨e.1,(Reaches.edge (show N.LocalEdge B _ _ from
      ⟨(Network.move_iff.mp e.2).2.2.1,ih.1⟩)).trans ih.2⟩)
  exact t.2

theorem local_limit (d : N.Valid) (part : N.Partition D B) (i : Fin n) :
    #(localRows N.states B i) ≤ 4 * D := by
  obtain ⟨y,l,uniq⟩ := Network.unique_label d i
  have su : localRows N.states B i ⊆ N.nearby B y ×ˢ (univ : Finset Bool) := by
    intro a h
    obtain ⟨x,w,k⟩ := (mem_filter.mp h).2
    have eq := uniq _ (Network.literal_iff.mp k).2
    exact mem_product.mpr ⟨eq ▸ w.near,mem_univ _⟩
  have b := card_le_card su
  simp only [card_product,card_univ,Fintype.card_bool] at b
  have w := part.nearby y
  omega

end SparseMasn
