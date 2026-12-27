module

public import ReticulateTargets.Contraction

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H P T : Network} {x y z u v w a b r : ℕ}


def Stuck (N : Network) : Prop := N.arcs ≠ ∅ ∧ ∀ p, N.pick p = N

lemma Stuck.rename (s : N.Stuck) (h : N.Binary) (σ : Perm) : (N.ren σ).Stuck := by
  refine ⟨fun e => s.1 (ren_arcs_empty.mp e),?_⟩
  intro p
  have q := ren_pick σ h (act σ.symm p)
  rw [s.2,show act σ (act σ.symm p) = p by simp [act]] at q
  exact q.symm

lemma Stuck.blocks (s : N.Stuck) (S : List Pair) : (N.reduce S).arcs ≠ ∅ := by
  induction S with
  | nil => exact s.1
  | cons p S ih => rw [reduce_cons,s.2]; exact ih

lemma binary_split (h : N.Binary) (n : ¬N.Atom) :
    ∃ B H : Network, N = B.fill H.root H ∧ B.Link H.root H ∧ B.Binary ∧ H.Binary ∧
      B.arcs ≠ ∅ ∧ H.arcs ≠ ∅ := by
  unfold Atom at n
  push Not at n
  obtain ⟨⟨x,y⟩,b,n⟩ := n
  have f : N.E x y := b.1
  have g := (bridge_iff h f).mp b
  have l := g.link h.clean f
  exact ⟨_,_,(N.branch_fill y).symm,l,g.crown_binary h f,g.branch_binary h f n,
    ne_empty_iff_nonempty.mpr ⟨_,crown_edge.mpr ⟨f,h.clean.no_back f⟩⟩,by
      intro e
      have hy : y ∈ (N.branch y).leaves := by rw [empty_leaves e];exact mem_singleton_self _
      have t := (mem_leaf.mp hy).2
      rw [branch_out (y := y) (a := y) .refl] at t
      exact n (mem_leaf.mpr ⟨f.right,t⟩)⟩

def Obstructed (N : Network) := ∃ T, N.Display T ∧ T.Stuck

lemma Link.obstructed (l : B.Link x H) (b : B.Binary) (k : H.Binary)
    (m : B.Obstructed) : (B.fill x H).Obstructed := by
  obtain ⟨T,t,z⟩ := m
  by_cases n : x ∉ T.leaves
  · exact ⟨_,l.display_outer b k t n,z⟩
  push Not at n
  obtain ⟨y,hy⟩ := k.clean.leaves
  have d := k.singleton hy
  refine ⟨_,l.display_both b k t d n,?_⟩
  rw [(l.display t d n).end_fill]
  exact z.rename (t.binary b) _

lemma high_obstruction (h : N.Binary) (hi : ¬LevelOne N) : N.Obstructed := by
  induction N using (measure fun M : Network => M.arcs.card).wf.induction with
  | h N ih =>
    by_cases a : N.Atom
    · by_cases acts : ∃ p, N.pick p ≠ N
      · obtain ⟨p,m⟩ := acts
        obtain ⟨_,k⟩ := (pick_cases N p).resolve_left m
        obtain ⟨v,r,d⟩ := k.sprout h
        have less : (N.strip v p.2 r).arcs.card < N.arcs.card := by
          have le : (N.strip v p.2 r).arcs.card ≤ (N.trim (v,p.2)).arcs.card :=
            card_image_le.trans (card_filter_le ..)
          exact le.trans_lt (card_erase_lt_of_mem d.stem)
        obtain ⟨T,t,z⟩ := ih _ less (d.binary_strip a hi) (d.high_strip a hi)
        exact ⟨_,d.retreat hi t,z⟩
      push Not at acts
      refine ⟨N,h.display,?_,acts⟩
      intro e
      refine hi (one_hybrid_level h ?_)
      intro x hx
      have := (mem_ret.mp hx).2
      simp [inDegree,parents,e] at this
    obtain ⟨B,H,rfl,l,b,k,nb,nk⟩ := binary_split h a
    have less := l.less nb nk
    by_cases lo : LevelOne B
    · have t : ¬LevelOne H := fun lh => hi ((l.level_iff b k).mpr ⟨lo,lh⟩)
      obtain ⟨T,d,z⟩ := ih _ less.2 k t
      exact ⟨T,l.display_inner b k d,z⟩
    exact l.obstructed b k (ih _ less.1 b lo)

end
end Network
end ReticulateTargets
