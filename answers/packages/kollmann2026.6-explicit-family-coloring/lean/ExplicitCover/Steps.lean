module

public import ExplicitCover.Defs

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

variable {T U V W : Tree} {p q : Pick} {A X Y : Finset ℕ} {x y z : ℕ}
    {S L R : List Pick} {b d : Bool}

@[simp] lemma Tree.tip_leaves (x : ℕ) : (tip x).leaves = {x} := by simp [leaves, labels]

@[simp] lemma Tree.fork_leaves (U V : Tree) : (fork U V).leaves = U.leaves ∪ V.leaves := by
  simp [leaves, labels]

@[simp] lemma Tree.mem_leaves : x ∈ T.leaves ↔ x ∈ T.labels := by simp [leaves]

lemma Tree.nodup : (fork U V).labels.Nodup ↔
    U.labels.Nodup ∧ V.labels.Nodup ∧ Disjoint U.leaves V.leaves := by
  rw [labels, List.nodup_append, Finset.disjoint_left]
  simp only [mem_leaves]
  grind

lemma Tree.restrict_none : T.restrict A = none ↔ T.leaves ∩ A = ∅ := by
  induction T with
  | tip x => simp [restrict, Finset.ext_iff]
  | fork a b l r =>
    rw [fork_leaves, union_inter_distrib_right, union_eq_empty, ← l, ← r, restrict]
    cases a.restrict A <;> cases b.restrict A <;> simp

lemma Tree.restrict_sub (h : T.restrict A = some U) : U.leaves ⊆ T.leaves := by
  induction T generalizing U with
  | tip x =>
    simp only [restrict] at h
    split at h
    · cases h; exact Subset.rfl
    contradiction
  | fork a b l r =>
    rw [restrict] at h
    cases ea : a.restrict A <;> cases eb : b.restrict A <;> simp [ea, eb] at h
    · subst U; rw [fork_leaves]; exact (r eb).trans subset_union_right
    · subst U; rw [fork_leaves]; exact (l ea).trans subset_union_left
    subst U
    rw [fork_leaves, fork_leaves]
    exact union_subset_union (l ea) (r eb)

lemma Tree.active (h : T.leaves ∩ A ≠ ∅) : ∃ U, T.restrict A = some U :=
  Option.ne_none_iff_exists'.mp (mt restrict_none.mp h)

lemma Target.active (h : Target T A) : T.leaves ∩ A ≠ ∅ := by
  rw [inter_eq_right.mpr h.2]
  exact h.1.ne_empty

@[simp] lemma Tree.reduce_nil (T : Tree) : T.reduce [] = T := rfl

@[simp] lemma Tree.reduce_cons (T : Tree) (p : Pick) (S : List Pick) :
    T.reduce (p :: S) = (T.pick p).reduce S := rfl

def cross (x y : ℕ) (d : Bool) : Pick := if d then (x, y) else (y, x)

def win (x y : ℕ) (d : Bool) : ℕ := if d then y else x

lemma fork_step (U V : Tree) (p : Pick) :
    (fork U V).pick p = fork (U.pick p) (V.pick p) ∨
      ∃ x y d, U = tip x ∧ V = tip y ∧ p = cross x y d ∧
        (fork U V).pick p = tip (win x y d) := by
  rcases p with ⟨a,b⟩
  cases U with
  | tip x =>
    cases V with
    | tip y =>
      rw [pick, pick, pick]
      split
      · rename_i h
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inr ⟨_,_,true,rfl,rfl,rfl,rfl⟩
        exact .inr ⟨_,_,false,rfl,rfl,rfl,rfl⟩
      exact .inl rfl
    | fork => exact .inl rfl
  | fork => exact .inl rfl

lemma Tree.pick_subset (T : Tree) (p : Pick) : (T.pick p).leaves ⊆ T.leaves := by
  induction T with
  | tip x => exact Subset.rfl
  | fork a b l r =>
    rcases fork_step a b p with h|⟨x,y,d,rfl,rfl,rfl,h⟩
    · rw [h, fork_leaves, fork_leaves]; exact union_subset_union l r
    rw [h, fork_leaves]
    cases d <;> simp [win]

lemma Tree.support (h : T.pick p ≠ T) : p.1 ∈ T.leaves ∧ p.2 ∈ T.leaves := by
  induction T with
  | tip x => exact (h rfl).elim
  | fork a b l r =>
    rw [fork_leaves]
    rcases fork_step a b p with e|⟨x,y,d,rfl,rfl,rfl,e⟩
    · by_cases a' : a.pick p = a
      · have m := r fun f => h (by rw [e,a',f])
        exact ⟨mem_union_right _ m.1, mem_union_right _ m.2⟩
      have m := l a'
      exact ⟨mem_union_left _ m.1, mem_union_left _ m.2⟩
    cases d <;> simp [cross]

lemma Tree.miss (h : p.1 ∉ T.leaves ∨ p.2 ∉ T.leaves) : T.pick p = T := by
  by_contra e
  exact h.elim (fun n => n (support e).1) (fun n => n (support e).2)

lemma Tree.left_step (h : p.1 ∉ V.leaves) (k : p.2 ∉ V.leaves) :
    (fork U V).pick p = fork (U.pick p) V := by
  rcases fork_step U V p with e|⟨x,y,d,rfl,rfl,rfl,e⟩
  · rw [e, miss (.inl h)]
  cases d <;> simp [cross] at h k

lemma Tree.right_step (h : p.1 ∉ U.leaves) (k : p.2 ∉ U.leaves) :
    (fork U V).pick p = fork U (V.pick p) := by
  rcases fork_step U V p with e|⟨x,y,d,rfl,rfl,rfl,e⟩
  · rw [e, miss (.inl h)]
  cases d <;> simp [cross] at h k

lemma Tree.reduce_sub (T : Tree) (S : List Pick) : (T.reduce S).leaves ⊆ T.leaves := by
  induction S generalizing T with
  | nil => exact Subset.rfl
  | cons p S ih => exact (ih _).trans (T.pick_subset p)

lemma Tree.final_mem (h : T.reduce S = tip x) : x ∈ T.leaves := by
  apply T.reduce_sub S
  rw [h,tip_leaves]; exact mem_singleton_self _

lemma step_parts (h : Disjoint U.leaves V.leaves)
    (m : (fork U V).pick p ≠ fork U V) :
    (U.pick p ≠ U ∧ (fork U V).pick p = fork (U.pick p) V) ∨
    (V.pick p ≠ V ∧ (fork U V).pick p = fork U (V.pick p)) ∨
    ∃ x y d, U = tip x ∧ V = tip y ∧ p = cross x y d ∧
      (fork U V).pick p = tip (win x y d) := by
  rcases fork_step U V p with e|e
  · by_cases a : U.pick p = U
    · exact .inr (.inl ⟨fun f => m (by rw [e,a,f]),by rw [e,a]⟩)
    have k := support a
    exact .inl ⟨a,left_step (Finset.disjoint_left.mp h k.1) (Finset.disjoint_left.mp h k.2)⟩
  exact .inr (.inr e)

lemma Tree.step (nd : T.labels.Nodup) (m : T.pick p ≠ T) :
    (T.pick p).labels.Nodup ∧ p.1 ≠ p.2 ∧ (T.pick p).leaves = T.leaves.erase p.1 := by
  induction T with
  | tip z => exact (m rfl).elim
  | fork a b l r =>
    obtain ⟨ha,hb,d⟩ := nodup.mp nd
    rcases step_parts d m with ⟨k,e⟩|⟨k,e⟩|⟨x,y,c,rfl,rfl,rfl,e⟩
    · obtain ⟨n,w,s⟩ := l ha k
      have hb' := Finset.disjoint_left.mp d (support k).1
      rw [e, nodup, fork_leaves, fork_leaves, s]
      refine ⟨⟨n,hb,d.mono_left (erase_subset _ _)⟩,w,?_⟩
      ext z
      simp only [mem_erase,mem_union]
      grind
    · obtain ⟨n,w,s⟩ := r hb k
      have ha' := Finset.disjoint_right.mp d (support k).1
      rw [e, nodup, fork_leaves, fork_leaves, s]
      refine ⟨⟨ha,n,d.mono_right (erase_subset _ _)⟩,w,?_⟩
      ext z
      simp only [mem_erase,mem_union]
      grind
    have hn : x ≠ y := by simpa using d
    rw [e, fork_leaves]
    cases c <;> simp [labels,cross,win,hn,Ne.symm hn,Finset.ext_iff]; grind

end ExplicitCover
