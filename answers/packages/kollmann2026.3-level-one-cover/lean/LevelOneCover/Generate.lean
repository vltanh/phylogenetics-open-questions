module

public import LevelOneCover.Evaluate
public import LevelOneCover.Separated

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

namespace Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

lemma binary_or_split (h : Binary N) : N.Atom ∨
    ∃ B H, N = B.fill H.root H ∧ B.Link H.root H ∧ Binary B ∧ Binary H ∧
      B.arcs ≠ ∅ ∧ H.arcs ≠ ∅ := by
  by_cases a : N.Atom
  · exact Or.inl a
  right
  unfold Atom at a
  push Not at a
  obtain ⟨⟨x,y⟩,b,n⟩ := a
  have f : N.E x y := b.1
  have g := (bridge_iff h f).mp b
  have l := g.link h.clean f
  have hb := g.crown_binary h f
  have hh := g.branch_binary h f n
  refine ⟨_,_,(N.branch_fill y).symm,l,hb,hh,?_,?_⟩
  · exact ne_empty_iff_nonempty.mpr ⟨_,crown_edge.mpr ⟨f,h.clean.no_back f⟩⟩
  intro he
  have hy : y ∈ (N.branch y).leaves := by rw [empty_leaves he];exact mem_singleton_self _
  have h₀ := (mem_leaf.mp hy).2
  rw [branch_out (y := y) (a := y) .refl] at h₀
  exact n (mem_leaf.mpr ⟨f.right,h₀⟩)

lemma binary_induction {P : Network → Prop} (h : Binary N)
    (base : ∀ N, Binary N → N.Atom → P N)
    (split : ∀ B H : Network, B.Link H.root H → Binary B → Binary H →
      B.arcs ≠ ∅ → H.arcs ≠ ∅ → P B → P H → P (B.fill H.root H)) : P N := by
  induction N using (measure fun A : Network => A.arcs.card).wf.induction with
  | h N ih =>
    rcases binary_or_split h with a|⟨B,H,rfl,l,b,k,m,n⟩
    · exact base N h a
    have less := l.less m n
    exact split B H l b k m n (ih B less.1 b) (ih H less.2 k)


lemma generated_iff : N.Generated ↔ N.Binary ∧ FiniteCover N := by
  constructor
  · intro a
    induction a with
    | base b _ h => exact ⟨b,(localTest_iff b).mp h⟩
    | join l _ _ u v =>
      exact ⟨l.binary u.1 v.1,(finite_parts l u.1 v.1).mpr ⟨u.2,v.2⟩⟩
  rintro ⟨h,f⟩
  revert f
  apply binary_induction h
  · exact fun _ b a s => .base b a ((localTest_iff b).mpr s)
  intro B H l b k _ _ ih ig a
  obtain ⟨u,v⟩ := (finite_parts l b k).mp a
  exact .join l (ih u) (ig v)

lemma Link.count (l : B.Link x H) :
    (B.fill x H).leaves.card + 1 = B.leaves.card + H.leaves.card := by
  have d : Disjoint (B.leaves.erase x) H.leaves := by
    refine disjoint_left.mpr ?_
    intro z a b
    obtain ⟨n,h⟩ := mem_erase.mp a
    exact l.above (B.leaf_nodes h) n (H.leaf_nodes b)
  rw [l.leaves,card_union_of_disjoint d]
  have := card_erase_add_one l.hole
  omega

end
end Network
end LevelOneCover
