module

public import ExplicitCover.Weave

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {T U V W : Tree} {p q : Pick} {A X Y : Finset ℕ} {x y z : ℕ}
    {S L R : List Pick} {b d : Bool}

lemma final_cross (a : y ∉ U.leaves) (b : x ∉ V.leaves)
    (e : (fork U V).pick (cross x y d) = tip z) : U = tip x ∧ V = tip y := by
  rcases fork_step U V (cross x y d) with w|⟨i,j,f,rfl,rfl,k,_⟩
  · rw [w] at e; cases e
  change y ∉ (tip i).leaves at a
  change x ∉ (tip j).leaves at b
  rw [tip_leaves,mem_singleton] at a b
  cases d <;> cases f <;> simp [cross] at k <;> grind

lemma covers_tip (e : T.restrict A = some U) (r : T.reduce S = tip x) :
    Covers T S A b ↔ ∃ z, U.reduce S = tip z ∧ (b = true → x = z) := by
  simp [Covers, e, r]

lemma covers_survive (e : T.restrict A = some U) (r : T.reduce S = tip x) :
    Covers T S A true ↔ U.reduce S = tip x := by simp [covers_tip e r]

variable (m : Schedule U V S L R x y d) (h : Disjoint U.leaves V.leaves)

include m h

lemma Schedule.left_only (a : U.leaves ∩ A ≠ ∅) (e : V.leaves ∩ A = ∅) (b : Bool) :
    Covers (fork U V) S A b ↔ (b = true → d = false) ∧ Covers U L A b := by
  obtain ⟨T,t⟩ := active a
  have i : (fork U V).restrict A = some T := by rw [Tree.restrict,t,restrict_none.mpr e]
  have eq := (m.simulate h (restrict_sub t) Subset.rfl).1
  have n : y ∉ T.leaves := fun w =>
    Finset.disjoint_left.mp h (restrict_sub t w) (final_mem m.ymem)
  rw [covers_tip i (m.full h).2,covers_tip t m.xmem,eq]
  cases b <;> cases d <;> simp [win]
  intro f
  exact n (final_mem f)

lemma Schedule.right_only (a : U.leaves ∩ A = ∅) (e : V.leaves ∩ A ≠ ∅) (b : Bool) :
    Covers (fork U V) S A b ↔ (b = true → d = true) ∧ Covers V R A b := by
  obtain ⟨W,t⟩ := active e
  have i : (fork U V).restrict A = some W := by rw [Tree.restrict,restrict_none.mpr a,t]
  have eq := (m.simulate h Subset.rfl (restrict_sub t)).2.1
  have n : x ∉ W.leaves := fun w =>
    Finset.disjoint_right.mp h (restrict_sub t w) (final_mem m.xmem)
  rw [covers_tip i (m.full h).2,covers_tip t m.ymem,eq]
  cases b <;> cases d <;> simp [win]
  intro f
  exact n (final_mem f)

lemma Schedule.both (a : U.leaves ∩ A ≠ ∅) (e : V.leaves ∩ A ≠ ∅) (b : Bool) :
    Covers (fork U V) S A b ↔ Covers U L A true ∧ Covers V R A true := by
  obtain ⟨T,t⟩ := active a
  obtain ⟨W,w⟩ := active e
  have i : (fork U V).restrict A = some (fork T W) := by rw [Tree.restrict,t,w]
  have eq := (m.simulate h (restrict_sub t) (restrict_sub w)).2.2
  rw [covers_tip i (m.full h).2,covers_survive t m.xmem,covers_survive w m.ymem,eq]
  constructor
  · rintro ⟨z,hz,_⟩
    exact final_cross (fun k =>
      Finset.disjoint_left.mp h (restrict_sub t (T.reduce_sub L k)) (final_mem m.ymem))
      (fun k => Finset.disjoint_right.mp h (restrict_sub w (W.reduce_sub R k)) (final_mem m.xmem)) hz
  rintro ⟨e,f⟩
  rw [e,f]
  exact ⟨_,collapse _ _ _,fun _ => rfl⟩

end ExplicitCover
