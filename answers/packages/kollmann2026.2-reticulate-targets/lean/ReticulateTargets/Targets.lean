module

public import ReticulateTargets.Gall

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B H T U : Network} {x y z : ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

variable {N M : Network}

lemma level_row (h : LevelOne N) : ∃ S, MinimalReduction N S ∧ TreeChildSequence S := by
  apply level_induction h
  · intro N h a
    rcases a.cases h with t|⟨_,g⟩
    · obtain ⟨S,m,_⟩ := t.row 0
      exact ⟨_,m,t.tc m⟩
    exact g.row
  · intro B H l b k _ _ ih ik
    obtain ⟨O,o,t⟩ := ih
    obtain ⟨I,i,u⟩ := ik
    exact ⟨_,((compose H.root k.1 i o).full b.1 k.1 l).1,assemble_tc l k.1 i o u t⟩

lemma display_level (h : LevelOne N) (d : N.Display M) : LevelOne M := by
  revert M
  apply level_induction h
  · intro N h a M d
    exact one_hybrid_level (d.binary h.1) fun _ hx _ hy =>
      a.unique h (d.ret h.1 hx) (d.ret h.1 hy)
  · intro B H l b k _ _ ih ik M d
    rcases (l.display_iff b.1 k.1).mp d with ⟨e,_⟩|⟨T,U,t,u,m,rfl⟩
    · exact ih e
    exact (l.display t u m).level (ih t) (ik u)

lemma sub_level (h : LevelOne N) (d : Subnetwork N M) : LevelOne M := by
  obtain ⟨P,e,i⟩ := (sub_iff h.1).mp d
  obtain ⟨σ,rfl,_⟩ := iso_rep i
  exact level_ren _ (display_level h e)

lemma Network.Link.display_inner (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    (d : H.Display T) : (B.fill x H).Display T :=
  (l.display_iff b k).mpr (.inr ⟨_,_,b.singleton l.hole,d,by simp,(fill_tip _ _).symm⟩)

lemma Network.Link.display_outer (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    (d : B.Display T) (m : x ∉ T.leaves) : (B.fill x H).Display T :=
  (l.display_iff b k).mpr (.inl ⟨d,m⟩)

lemma Network.Link.display_both (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    (t : B.Display T) (u : H.Display U) (m : x ∈ T.leaves) :
    (B.fill x H).Display (T.fill x U) :=
  (l.display_iff b k).mpr (.inr ⟨_,_,t,u,m,rfl⟩)

def Common (N : Network) : Prop :=
  ∀ M, N.Display M → ∃ S, MinimalReduction N S ∧ Reduced N M S true

lemma Network.Link.common (l : B.Link x H) (b : LevelOne B) (k : LevelOne H)
    (f : Common B) (g : Common H) : Common (B.fill x H) := by
  intro M d
  rcases (l.display_iff b.1 k.1).mp d with ⟨t,n⟩|⟨T,U,t,u,m,rfl⟩
  · obtain ⟨O,o,ro⟩ := f _ t
    obtain ⟨I,i,_⟩ := level_row k
    have a := compose x k.1 i o
    exact ⟨_,(a.full b.1 k.1 l).1,(a.skip_ok l b.1 k.1 t n true).mpr ro⟩
  obtain ⟨O,o,ro⟩ := f _ t
  obtain ⟨I,i,ri⟩ := g _ u
  have a := compose x k.1 i o
  refine ⟨_,(a.full b.1 k.1 l).1,?_⟩
  by_cases n : T.arcs = ∅
  · have e := empty_from_leaf n m
    rw [e,fill_tip]
    rw [e,reduced_tip] at ro
    exact (a.only_ok l b.1 k.1 u true).mpr ⟨ri,ro⟩
  exact (a.both_ok l b.1 k.1 t u m n true).mpr ⟨ro,ri⟩

def Miss (N : Network) (tc hybrid : Bool) : Prop :=
  ∃ T, N.Display T ∧ T.leaves.card = 2 ∧ (hybrid = true → T.reticulations.card = 1) ∧
    ∀ S, MinimalReduction N S → (tc = true → TreeChildSequence S) → ¬Reduced N T S false

lemma two_large (h : T.leaves.card = 2) : T.arcs ≠ ∅ := by
  intro e
  rw [empty_leaves e,card_singleton] at h
  contradiction

lemma Network.Link.miss_inner {tc u : Bool} (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    (m : Miss H tc u) : Miss (B.fill x H) tc u := by
  obtain ⟨T,t,c,r,z⟩ := m
  refine ⟨_,l.display_inner b k t,c,r,?_⟩
  intro S hs ht hr
  obtain ⟨I,O,a⟩ := l.factor b k hs
  exact z I (a.rows b k).1 (fun e => (a.tc b k l (ht e)).1)
    ((a.only_ok l b k t false).mp hr).1

lemma Network.Link.miss_outer {tc u : Bool} (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    (m : Miss B tc u) : Miss (B.fill x H) tc u := by
  obtain ⟨T,t,c,r,z⟩ := m
  by_cases n : x ∉ T.leaves
  · refine ⟨_,l.display_outer b k t n,c,r,?_⟩
    intro S hs ht hr
    obtain ⟨I,O,a⟩ := l.factor b k hs
    exact z O (a.rows b k).2 (fun e => (a.tc b k l (ht e)).2)
      ((a.skip_ok l b k t n false).mp hr)
  push Not at n
  obtain ⟨y,hy⟩ := k.clean.leaves
  have d := k.singleton hy
  have lk := l.display t d n
  refine ⟨_,l.display_both b k t d n,?_,?_,?_⟩
  · rw [lk.end_fill,ren_leaves,card_image_of_injective _ (Equiv.swap _ _).injective,c]
  · rw [lk.end_fill,ren_rets,card_image_of_injective _ (Equiv.swap _ _).injective]
    exact r
  intro S hs ht hr
  obtain ⟨I,O,a⟩ := l.factor b k hs
  exact z O (a.rows b k).2 (fun e => (a.tc b k l (ht e)).2)
    ((a.both_ok l b k t d n (two_large c) false).mp hr).1

def Locked (N : Network) (x : ℕ) : Prop :=
  x ∈ N.leaves ∧ ∀ S, MinimalReduction N S → TreeChildSequence S → wins N S ≠ x

lemma has_lock (h : LevelOne N) : N.reticulations ≠ ∅ → ∃ x, Locked N x := by
  apply level_induction h
  · intro N h a r
    obtain ⟨v,k⟩ := ne_empty_iff_nonempty.mp r
    have g : N.Gall v := ⟨h,a,k⟩
    obtain ⟨x,hx,e⟩ := g.child
    refine ⟨_,hx,?_⟩
    rintro (_|⟨p,S⟩) hs tc he
    · exact g.nonempty hs.2.2
    obtain ⟨_,hp⟩ := hs.first
    have eq := (children_unique.mp (child_of_one (ret_degree h.1 k) e) _).mp (g.first hp).2.1
    exact hs.no_first h.1 tc List.mem_cons_self (eq.trans he.symm)
  intro B H l b k _ _ ib ik ne
  have sub (u : ℕ) (hu : u ∈ B.leaves) (nu : u ≠ H.root)
      (v : ℕ) (hv : v ∈ H.leaves) : Equiv.swap H.root v u = u :=
    Equiv.swap_apply_of_ne_of_ne nu fun eq =>
      disjoint_left.mp l.sep (mem_erase.mpr ⟨nu,hu⟩) (eq.symm ▸ hv)
  by_cases e : H.reticulations = ∅
  · have hn : B.reticulations ≠ ∅ := by simpa [l.ret b.1 k.1,e] using ne
    obtain ⟨u,hu,q⟩ := ib hn
    by_cases eq : u = H.root
    · subst u
      obtain ⟨v,hv⟩ := k.1.clean.leaves
      refine ⟨v,by rw [l.leaves];exact mem_union_right _ hv,?_⟩
      intro S m t r
      obtain ⟨I,O,z⟩ := l.factor b.1 k.1 m
      obtain ⟨i,o⟩ := z.rows b.1 k.1
      have no := q _ o (z.tc b.1 k.1 l t).2
      rw [(z.full b.1 k.1 l).2,sub _ (o.winner b.1) no _ (i.winner k.1)] at r
      exact disjoint_left.mp l.sep (mem_erase.mpr ⟨no,o.winner b.1⟩) (r.symm ▸ hv)
    refine ⟨u,by rw [l.leaves];exact mem_union_left _ (mem_erase.mpr ⟨eq,hu⟩),?_⟩
    intro S m t r
    obtain ⟨I,O,z⟩ := l.factor b.1 k.1 m
    obtain ⟨i,o⟩ := z.rows b.1 k.1
    rw [(z.full b.1 k.1 l).2] at r
    exact q _ o (z.tc b.1 k.1 l t).2 ((Equiv.swap H.root (wins H I)).injective
      (r.trans (sub _ hu eq _ (i.winner k.1)).symm))
  obtain ⟨v,hv,q⟩ := ik e
  refine ⟨v,by rw [l.leaves];exact mem_union_right _ hv,?_⟩
  intro S m t r
  obtain ⟨I,O,z⟩ := l.factor b.1 k.1 m
  obtain ⟨i,o⟩ := z.rows b.1 k.1
  rw [(z.full b.1 k.1 l).2] at r
  by_cases eq : wins B O = H.root
  · rw [eq,Equiv.swap_apply_left] at r
    exact q _ i (z.tc b.1 k.1 l t).1 r
  rw [sub _ (o.winner b.1) eq _ (i.winner k.1)] at r
  exact disjoint_left.mp l.sep (mem_erase.mpr ⟨eq,o.winner b.1⟩) (r.symm ▸ hv)

lemma Network.Link.proper (l : B.Link x H) (b : LevelOne B) (k : LevelOne H)
    (m : B.arcs ≠ ∅) (nr : H.reticulations ≠ ∅) : Miss (B.fill x H) true false := by
  obtain ⟨y,hy,no⟩ := has_lock k nr
  obtain ⟨T,t,a,c,ne⟩ := b.1.pair l.hole m (level_tc b)
  have u := k.1.singleton hy
  refine ⟨_,l.display_both b.1 k.1 t u a,?_,by simp,?_⟩
  · rw [(l.display t u a).end_fill,ren_leaves,
      card_image_of_injective _ (Equiv.swap _ _).injective,c]
  intro S hs ht hr
  obtain ⟨I,O,z⟩ := l.factor b.1 k.1 hs
  have ok := ((z.both_ok l b.1 k.1 t u a ne false).mp hr).2
  exact no _ (z.rows b.1 k.1).1 (z.tc b.1 k.1 l (ht rfl)).1
    ((reduced_tip true).mp ok rfl)

end
end ReticulateTargets
