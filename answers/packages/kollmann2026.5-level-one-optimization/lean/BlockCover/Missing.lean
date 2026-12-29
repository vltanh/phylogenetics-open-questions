module

public import BlockCover.Pinned

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section
open scoped Classical
open Network
namespace Network

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A Y Z K : Finset ℕ} {p q : Pair} {e : Arc} {S I O : List Pair}

namespace Gall
variable (g : N.Gall r)
include g

lemma side_miss (n : ¬N.E N.root r) (u₀ : N.E N.root u) (stop : ¬N.E u r) :
    Miss N := by
  have b := g.binary
  obtain ⟨x,hx,f⟩ := g.child
  have neq : u ≠ r := by rintro rfl;exact n u₀
  obtain ⟨a,_,e,_,ha,_⟩ := g.side u₀.right (g.root_child u₀) (u₀.nonroot b.clean) neq
  have xa := label_ne b f e neq.symm hx
  obtain ⟨T,t,leaves⟩ := b.any_display (insert_subset hx (singleton_subset_iff.mpr ha))
    (insert_nonempty _ _)
  refine ⟨_,t,Or.inl (by simp [leaves,xa]),?_⟩
  rintro (_|⟨⟨s,y⟩,S⟩) m tc ok
  · exact g.nonempty m.2.2
  obtain ⟨⟨v,w⟩,k⟩ := m.first
  obtain ⟨eq,i,j,d⟩ := g.first k
  change w = r at eq
  subst w
  change N.E r s at i
  have sy : s = x := (children_unique.mp (child_of_one (ret_degree b g.hybrid) f) _).mp i
  subst s
  have ne : a ≠ y := label_ne b e j (fun eq => stop (eq.symm ▸ d)) ha
  obtain ⟨z,q,w⟩ := other_parent (mem_ret.mp g.hybrid).2 d
  obtain ⟨c,p,lc,o⟩ := g.ordinary w (by rintro rfl;exact n w) f
  have ca := label_ne b e p (fun eq => stop (eq.symm ▸ w)) ha
  have ch : {x,c} ∈ (N.pick (x,y)).deck (N.pick (x,y)).leaves := by
    rw [g.ret_leaves k,g.after_deck k Subset.rfl]
    exact g.retained d q.symm o
  rw [TreeChildSequence] at tc
  have h := (g.after k).pinned ch o.ne ca (m.tail b) tc.1
  have no := two_noop (S := (x,y)::S) leaves (by simp [ne,h]) (by
    rw [List.mem_cons,not_or]
    exact ⟨fun t => xa (congrArg Prod.fst t.symm),fun t => tc.1 _ t rfl⟩)
  have a₀ := ok.1
  rw [no] at a₀
  have card : T.leaves.card = 2 := by simp [leaves,xa]
  rw [empty_leaves a₀,card_singleton] at card
  contradiction

lemma bad (p : ¬N.Good) : Miss N := by
  by_cases f : N.E N.root r
  · by_cases l : LongShortcut N
    · obtain ⟨T,t,e,z⟩ := g.triple l
      exact ⟨_,t,Or.inr e,fun S m _ => z S m⟩
    obtain ⟨u,n,c⟩ := other_child (g.binary.root_two g.nonempty) f
    obtain ⟨a,v,j,k,ha,nv⟩ := g.side c.right (g.root_child c) (c.nonroot g.binary.clean) n.symm
    by_cases e : v = r
    · subst v; exact (p (Or.inr ⟨_,g.ret,Or.inl ⟨f,Or.inl ⟨_,c,k⟩⟩⟩)).elim
    obtain ⟨b,t,d,m,hb,nt⟩ := g.side k.right nv (k.nonroot g.binary.clean) e
    have tr : t = r := by_contra fun ne => l ((long_iff g.binary.clean).mpr
      ⟨_,_,_,_,_,f,c,k,m,strict_of_ne (g.flow m.right nt) ne⟩)
    subst t
    exact (p (Or.inr ⟨_,g.ret,Or.inl ⟨f,Or.inr ⟨_,_,c,k,m⟩⟩⟩)).elim
  obtain ⟨s,t,n,h⟩ := out_two.mp (g.binary.root_two g.nonempty)
  have i : N.E N.root s := mem_children.mp (by simp [h])
  have j : N.E N.root t := mem_children.mp (by simp [h])
  by_cases a : N.E s r
  · by_cases b : N.E t r
    · exact (p (Or.inr ⟨_,g.ret,Or.inr ⟨s,t,n,i,j,a,b⟩⟩)).elim
    exact g.side_miss f j b
  exact g.side_miss f i a
end Gall

end Network
end
end BlockCover
