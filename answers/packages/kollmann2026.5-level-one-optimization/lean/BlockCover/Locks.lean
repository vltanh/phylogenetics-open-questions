module

public import BlockCover.Good

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A Y Z K : Finset ℕ} {p q : Pair} {e : Arc} {S I O : List Pair}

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

def Miss (N : Network) : Prop :=
  ∃ T, N.TreeDisplay T ∧ (T.leaves.card = 2 ∨ T.leaves.card = 3) ∧
    ∀ S, MinimalReduction N S → TreeChildSequence S → ¬Reduced N T S false

lemma Network.Link.proper (l : B.Link x H) (b : LevelOne B) (k : LevelOne H)
    (m : B.arcs ≠ ∅) (nr : H.reticulations ≠ ∅) : Miss (B.fill x H) := by
  obtain ⟨y,hy,no⟩ := has_lock k nr
  obtain ⟨P,d,hx,e,_⟩ := b.1.pair l.hole m (level_tc b)
  obtain ⟨T,t,w⟩ := b.1.any_display d.leaves (d.binary b.1).clean.leaves
  have a : x ∈ T.leaves := w.symm ▸ hx
  have ne : T.arcs ≠ ∅ := by
    intro z
    rw [← w,empty_leaves z,card_singleton] at e
    contradiction
  have u := k.1.tip_display hy
  refine ⟨_,l.both b.1 k.1 t u a,Or.inl ?_,?_⟩
  · rw [(l.display t.display u.display a).end_fill,ren_leaves,
      card_image_of_injective _ (Equiv.swap _ _).injective,w,e]
  intro S hs ht hr
  obtain ⟨I,O,z⟩ := l.factor b.1 k.1 hs
  have ok := ((z.both_ok l b.1 k.1 t.display u.display a ne false).mp hr).2
  exact no _ (z.rows b.1 k.1).1 (z.tc b.1 k.1 l ht).1
    ((reduced_tip true).mp ok rfl)

lemma Miss.above (l : B.Link x H) (b : B.Binary) (h : H.Binary)
    (f : Miss B) : Miss (B.fill x H) := by
  obtain ⟨T,d,c,z⟩ := f
  by_cases n : x ∉ T.leaves
  · refine ⟨_,l.outer b h d n,c,?_⟩
    intro S s tc r
    obtain ⟨I,O,a⟩ := l.factor b h s
    exact z O (a.rows b h).2 (a.tc b h l tc).2 ((a.skip_ok l b h d.display n false).mp r)
  push Not at n
  obtain ⟨y,hy⟩ := h.clean.leaves
  have u := h.tip_display hy
  have e : T.arcs ≠ ∅ := by
    intro k
    rw [empty_leaves k,card_singleton] at c
    omega
  refine ⟨_,l.both b h d u n,?_,?_⟩
  · rw [(l.display d.display u.display n).end_fill,ren_leaves,
      card_image_of_injective _ (Equiv.swap _ _).injective]
    exact c
  intro S s tc r
  obtain ⟨I,O,a⟩ := l.factor b h s
  exact z O (a.rows b h).2 (a.tc b h l tc).2 ((a.both_ok l b h d.display u.display n e false).mp r).1

end
end BlockCover
