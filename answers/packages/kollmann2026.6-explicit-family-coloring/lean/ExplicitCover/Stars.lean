module

public import ExplicitCover.Defs
public import ExplicitCover.PairMode

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Stars
open Pairs

variable {T U V : Tree} {X Y A : Finset ℕ} {x y z n u v : ℕ} {o : Orientation}

def Fan (T : Tree) (o : Orientation) (x : ℕ) (Y : Finset ℕ) :=
  lastLeaf T o = x ∧ ∀ y ∈ Y ∩ T.leaves, Extends o (T.profile {x,y} true)

lemma lone (h : T.labels.Nodup) (a : x ∈ T.leaves) : ∃ o, lastLeaf T o = x := by
  obtain ⟨o,m⟩ := single_feasible T {x} true
  exact ⟨o,(extends_single h (inter_eq_right.mpr (singleton_subset_iff.mpr a))).mp m⟩

lemma all_lone (h : T.labels.Nodup) (Y : Finset ℕ) :
    (∃ o, ∀ y ∈ Y ∩ T.leaves, lastLeaf T o = y) ↔ (Y ∩ T.leaves).card ≤ 1 := by
  rw [card_le_one]
  constructor
  · rintro ⟨o,m⟩ x hx y hy
    exact (m _ hx).symm.trans (m _ hy)
  intro m
  rcases (Y ∩ T.leaves).eq_empty_or_nonempty with k|⟨x,hx⟩
  · exact ⟨fun _ => false,by simp [k]⟩
  obtain ⟨o,w⟩ := lone h (mem_inter.mp hx).2
  exact ⟨o,fun y hy => w.trans (m _ hx _ hy)⟩

lemma fan_left (h : (fork U V).labels.Nodup) (a : x ∈ U.leaves) :
    Fan (fork U V) o x Y ↔
    o [] = false ∧ Fan U (shift [false] o) x Y ∧
      ∀ y ∈ Y ∩ V.leaves, lastLeaf V (shift [true] o) = y := by
  obtain ⟨l,r,d⟩ := nodup.mp h
  have e := disjoint_left.mp d a
  have win : lastLeaf (fork U V) o = x ↔ o [] = false ∧ lastLeaf U (shift [false] o) = x := by
    rw [(canonical_rule U V o).2]
    have n : lastLeaf V (shift [true] o) ≠ x := fun t => e (t ▸ last_in ..)
    cases o [] <;> simp [ExplicitCover.win,n]
  have left (y) (k : y ∈ U.leaves) : Extends o ((fork U V).profile {x,y} true) ↔
      o [] = false ∧ Extends (shift [false] o) (U.profile {x,y} true) := by
    rw [extends_left (occupied x (by simp) a) (by
      apply disjoint_iff_inter_eq_empty.mp
      exact d.symm.mono_right (insert_subset a (singleton_subset_iff.mpr k)))]
    simp
  have right (y) (k : y ∈ V.leaves) : Extends o ((fork U V).profile {x,y} true) ↔
      lastLeaf U (shift [false] o) = x ∧ lastLeaf V (shift [true] o) = y := by
    rw [extends_both (occupied x (by simp) a) (occupied y (by simp) k),
      extends_single l (at_pair a (disjoint_right.mp d k)),
      extends_single r (x := y) (by rw [pair_comm];exact at_pair k e)]
  unfold Fan
  rw [win,fork_leaves,inter_union_distrib_left]
  constructor
  · rintro ⟨⟨m,z⟩,f⟩
    exact ⟨m,⟨z,fun y hy => ((left _ (mem_inter.mp hy).2).mp
      (f _ (mem_union_left _ hy))).2⟩,fun y hy => ((right _ (mem_inter.mp hy).2).mp
        (f _ (mem_union_right _ hy))).2⟩
  rintro ⟨m,⟨z,u⟩,v⟩
  refine ⟨⟨m,z⟩,fun y hy => ?_⟩
  rcases mem_union.mp hy with t|t
  · exact (left _ (mem_inter.mp t).2).mpr ⟨m,u y t⟩
  exact (right _ (mem_inter.mp t).2).mpr ⟨z,v y t⟩

lemma fan_right (h : (fork U V).labels.Nodup) (a : x ∈ V.leaves) :
    Fan (fork U V) o x Y ↔
    o [] = true ∧ Fan V (shift [true] o) x Y ∧
      ∀ y ∈ Y ∩ U.leaves, lastLeaf U (shift [false] o) = y := by
  obtain ⟨r,l,d⟩ := nodup.mp h
  have e := disjoint_right.mp d a
  have win : lastLeaf (fork U V) o = x ↔ o [] = true ∧ lastLeaf V (shift [true] o) = x := by
    rw [(canonical_rule U V o).2]
    have n : lastLeaf U (shift [false] o) ≠ x := fun t => e (t ▸ last_in ..)
    cases o [] <;> simp [ExplicitCover.win,n]
  have left (y) (k : y ∈ V.leaves) : Extends o ((fork U V).profile {x,y} true) ↔
      o [] = true ∧ Extends (shift [true] o) (V.profile {x,y} true) := by
    rw [extends_right (by
      apply disjoint_iff_inter_eq_empty.mp
      exact d.mono_right (insert_subset a (singleton_subset_iff.mpr k)))]
    simp
  have right (y) (k : y ∈ U.leaves) : Extends o ((fork U V).profile {x,y} true) ↔
      lastLeaf V (shift [true] o) = x ∧ lastLeaf U (shift [false] o) = y := by
    rw [extends_both (occupied y (by simp) k) (occupied x (by simp) a),
      extends_single l (at_pair a (disjoint_left.mp d k)),
      extends_single r (x := y) (by rw [pair_comm];exact at_pair k e),and_comm]
  unfold Fan
  rw [win,fork_leaves,inter_union_distrib_left,union_comm (Y ∩ U.leaves)]
  constructor
  · rintro ⟨⟨m,z⟩,f⟩
    exact ⟨m,⟨z,fun y hy => ((left _ (mem_inter.mp hy).2).mp
      (f _ (mem_union_left _ hy))).2⟩,fun y hy => ((right _ (mem_inter.mp hy).2).mp
        (f _ (mem_union_right _ hy))).2⟩
  rintro ⟨m,⟨z,u⟩,v⟩
  refine ⟨⟨m,z⟩,fun y hy => ?_⟩
  rcases mem_union.mp hy with t|t
  · exact (left _ (mem_inter.mp t).2).mpr ⟨m,u y t⟩
  exact (right _ (mem_inter.mp t).2).mpr ⟨z,v y t⟩

lemma viable (h : T.labels.Nodup) (a : x ∈ T.leaves) :
    (∃ o, Fan T o x Y) ↔ separate x Y T := by
  induction T with
  | tip z =>
    obtain rfl : x = z := by simpa using a
    exact iff_of_true ⟨fun _ => false,rfl,by simp [Extends,profile,profileFrom]⟩ trivial
  | fork U V l r =>
    obtain ⟨hl,hr,d⟩ := nodup.mp h
    rw [fork_leaves] at a
    rcases mem_union.mp a with c|c
    · rw [separate]
      simp only [fan_left h c,c,disjoint_left.mp d c,false_implies,and_true,
        forall_const,← l hl c,← all_lone hr]
      constructor
      · rintro ⟨o,_,u,v⟩
        exact ⟨⟨_,v⟩,⟨_,u⟩⟩
      rintro ⟨⟨u,a⟩,⟨v,b⟩⟩
      exact ⟨branch false v u,rfl,b,a⟩
    rw [separate]
    simp only [fan_right h c,c,disjoint_right.mp d c,false_implies,true_and,
      forall_const,← r hr c,← all_lone hl]
    constructor
    · rintro ⟨o,_,u,v⟩
      exact ⟨⟨_,v⟩,⟨_,u⟩⟩
    rintro ⟨⟨u,a⟩,⟨v,b⟩⟩
    exact ⟨branch true u v,rfl,b,a⟩

end Stars

/-- `lem:fan` A common survivor for a family of pairs. -/
theorem Proof.fan (T : Tree) (ht : T.labels.Nodup) (x : ℕ) (hx : x ∈ T.leaves)
    (Y : Finset ℕ) :
    (∃ o : Orientation, (T.canonicalFrom [] o).2 = x ∧
     ∀ y ∈ Y ∩ T.leaves, Extends o (T.profile {x,y} true)) ↔ Stars.separate x Y T := by
  exact Stars.viable ht hx

end ExplicitCover
