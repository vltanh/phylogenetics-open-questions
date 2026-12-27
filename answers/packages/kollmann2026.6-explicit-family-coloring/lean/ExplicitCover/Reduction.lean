module

public import ExplicitCover.Simulate

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open Finset Relation

namespace Raw
namespace Network
noncomputable section
open scoped Classical

variable {G H P Q B M N : Network} {r x y z : ℕ} {p : Pair} {S : List Pair}
variable {T U V : ExplicitCover.Tree} {A : Finset ℕ}

lemma Represents.reduction (g : Represents T G) (S : List Pair) :
    Represents (T.reduce S) (G.reduce S) ∧
    (ExplicitCover.Effective T S ↔ Effective G S) := by
  induction S generalizing T G with
  | nil => exact ⟨g,Iff.rfl⟩
  | cons p S ih =>
    obtain ⟨a,b⟩ := g.move p
    obtain ⟨e,m⟩ := ih a
    exact ⟨e,by rw [ExplicitCover.Effective,Effective,m]
                exact and_congr_left' ⟨g.moved a,mt b⟩⟩

lemma Represents.ok (g : Represents T G) (tc : Bool) :
    Minimal T S ↔ G.SequenceOK tc S := by
  obtain ⟨u,eff⟩ := g.reduction S
  obtain ⟨shortest,rule,_⟩ := Proof.shortest T g.tree.2.2 S
  constructor
  · intro m
    exact ⟨⟨g.leaves.symm ▸ (shortest.mp m).1,eff.mp m.1,u.end_iff.mpr m.2⟩,
      fun _ => rule m⟩
  exact fun ⟨⟨_,e,z⟩,_⟩ => ⟨eff.mpr e,u.end_iff.mp z⟩

lemma Represents.out (g : Represents T G) (S : List Pair) (x : ℕ) :
    T.reduce S = .tip x ↔ G.reduce S = Network.tip x := by
  have a := (g.reduction S).1
  constructor
  · intro u
    rw [u] at a
    exact a.leaf
  intro w
  have h : (G.reduce S).arcs = ∅ := by rw [w]; rfl
  obtain ⟨y,e⟩ := a.end_iff.mp h
  rw [e] at a
  have eq : x = y := congrArg Network.root (w.symm.trans a.leaf)
  rw [e,eq]

lemma Represents.cover (g : Represents T G) (u : Decorates T G A M)
    (m : Minimal T S) (s : Bool) :
    Covers T S A s ↔ Reduced G M S s := by
  obtain ⟨_,U,e,w⟩ := u
  constructor
  · rintro ⟨P,x,z,a,b⟩
    rw [e] at z
    cases z
    have t := (w.out S x).mp a
    refine ⟨by rw [t];rfl,fun p => ?_⟩
    rw [t,(g.out S x).mp (b p)]
  rintro ⟨a,b⟩
  refine ⟨U,_,e,(w.out S _).mpr (tip_of_empty a),fun z => ?_⟩
  have h := (g.reduction S).1.end_iff.mpr m.2
  rw [g.out,← b z]
  exact tip_of_empty h

lemma tree_tc (g : G.Tree) : G.TreeChild := by
  refine ⟨g.1,fun v _ hv => ?_⟩
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero hv)
  have e := mem_children.mp hw
  have ne : w ≠ G.root := by intro a; exact g.1.clean.root v (a ▸ e)
  refine ⟨w,hw,?_⟩
  rcases g.1.degree e.right ne with u|u
  · exact u.1
  exact (notMem_empty _ (g.2 ▸ mem_ret.mpr ⟨e.right,u.1⟩)).elim

end
end Network
end Raw

end ExplicitCover
