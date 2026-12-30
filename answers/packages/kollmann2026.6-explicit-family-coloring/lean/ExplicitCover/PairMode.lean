module

public import ExplicitCover.Allocation
public import ExplicitCover.Cherries
public import ExplicitCover.Color

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

def OnlyPairs (F : Family) := ∀ A ∈ F, A.card = 2

def Split (U V : Tree) (C : Family) :=
  ∀ A ∈ C, ∃ x ∈ U.leaves, ∃ y ∈ V.leaves, A = {x,y}

lemma OnlyPairs.nonempty (d : OnlyPairs F) (h : A ∈ F) : A.Nonempty :=
  card_pos.mp (by rw [d A h];decide)

lemma separated (d : Disjoint U.leaves V.leaves) (hx : x ∈ U.leaves) (hy : y ∈ V.leaves) :
    x ≠ y := by
  rintro rfl
  exact Finset.disjoint_left.mp d hx hy

lemma cross_split (d : Disjoint U.leaves V.leaves) (p : OnlyPairs F) :
    Split U V (crossing U V F) := by
  intro A h
  obtain ⟨hf,_,l,r⟩ := mem_filter.mp h
  obtain ⟨x,hx⟩ := Finset.ne_empty_iff_nonempty.mp l
  obtain ⟨y,hy⟩ := Finset.ne_empty_iff_nonempty.mp r
  obtain ⟨a,b⟩ := mem_inter.mp hx
  obtain ⟨c,e⟩ := mem_inter.mp hy
  exact ⟨x,a,y,c,(eq_of_subset_of_card_le (by simp [Finset.subset_iff,b,e] : ({x,y} : Finset ℕ) ⊆ A)
    (by rw [p A hf,card_pair (separated d a c)])).symm⟩

lemma Split.rev (s : Split U V C) : Split V U C := by
  intro A h
  obtain ⟨x,l,y,r,rfl⟩ := s A h
  exact ⟨y,r,x,l,pair_comm ..⟩

lemma Split.unique (s : Split U V C) (d : Disjoint U.leaves V.leaves)
    (h : A ∈ C) (a : x ∈ U.leaves) (b : y ∈ U.leaves) (c : x ∈ A) (e : y ∈ A) : x = y := by
  obtain ⟨u,_,v,f,rfl⟩ := s A h
  simp only [mem_insert,mem_singleton,separated d a f,separated d b f,or_false] at c e
  exact c.trans e.symm

lemma last_in (T : Tree) (o : Orientation) : lastLeaf T o ∈ T.leaves := by
  induction T generalizing o with
  | tip z => exact mem_singleton_self z
  | fork U V l r =>
    rw [(canonical_rule U V o).2, fork_leaves]
    unfold win
    split
    · exact mem_union_right _ (r _)
    exact mem_union_left _ (l _)

lemma unique_kept (h : T.labels.Nodup) (a : T.leaves ∩ A = {x}) :
    T.restrict A = some (tip x) := by
  induction T with
  | tip z =>
    have k : x ∈ (tip z).leaves ∩ A := by rw [a];simp
    obtain ⟨b,c⟩ := mem_inter.mp k
    obtain rfl : x = z := by simpa using b
    simp [Tree.restrict,c]
  | fork U V l r =>
    obtain ⟨hl,hr,d⟩ := nodup.mp h
    rw [fork_leaves,union_inter_distrib_right] at a
    have e : x ∈ U.leaves ∩ A ∪ V.leaves ∩ A := by rw [a];simp
    have c (z : ℕ) : z ∈ U.leaves ∩ A ∨ z ∈ V.leaves ∩ A ↔ z = x := by
      rw [← mem_union,a,mem_singleton]
    rw [Tree.restrict]
    rcases mem_union.mp e with u|v
    · have f : U.leaves ∩ A = {x} := by
        ext z
        rw [mem_singleton]
        exact ⟨fun k => (c z).mp (.inl k),
          by rintro rfl;exact u⟩
      have g : V.leaves ∩ A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        obtain rfl := (c z).mp (.inr hz)
        exact disjoint_left.mp d (mem_inter.mp u).1 (mem_inter.mp hz).1
      rw [l hl f,restrict_none.mpr g]
    have f : V.leaves ∩ A = {x} := by
      ext z
      rw [mem_singleton]
      exact ⟨fun k => (c z).mp (.inr k),by rintro rfl;exact v⟩
    have g : U.leaves ∩ A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain rfl := (c z).mp (.inl hz)
      exact disjoint_left.mp d (mem_inter.mp hz).1 (mem_inter.mp v).1
    rw [r hr f,restrict_none.mpr g]

lemma extends_single (h : T.labels.Nodup) (a : T.leaves ∩ A = {x}) :
    Extends o (T.profile A true) ↔ lastLeaf T o = x := by
  obtain ⟨_,b,c⟩ := canonical_matches T h o
  have j : T.leaves ∩ A ≠ ∅ := by rw [a];simp
  rw [← c A j, covers_survive (unique_kept h a) b]
  have d : ∀ S : List Pick, (tip x).reduce S = tip x := by
    intro S
    induction S with
    | nil => rfl
    | cons p S ih => exact ih
  simp [d,eq_comm]

lemma at_pair (a : x ∈ U.leaves) (b : y ∉ U.leaves) :
    U.leaves ∩ {x,y} = {x} := by
  ext z
  simp only [mem_inter,mem_insert,mem_singleton]
  grind

lemma cross_iff (h : (fork U V).labels.Nodup) (s : Split U V C) (a : A ∈ C) (b : Bool) :
    Extends o ((fork U V).profile A b) ↔
      A = {lastLeaf U (shift [false] o),lastLeaf V (shift [true] o)} := by
  obtain ⟨x,hx,y,hy,rfl⟩ := s _ a
  obtain ⟨l,r,d⟩ := nodup.mp h
  have e := at_pair hx (disjoint_right.mp d hy)
  have f : V.leaves ∩ {x,y} = {y} := by rw [pair_comm];exact at_pair hy (disjoint_left.mp d hx)
  rw [extends_both (by rw [e];simp) (by rw [f];simp),extends_single l e,extends_single r f]
  constructor
  · rintro ⟨p,q⟩
    rw [p,q]
  intro w
  have u : lastLeaf U (shift [false] o) ∈ ({x,y} : Finset ℕ) := by rw [w];simp
  have v : lastLeaf V (shift [true] o) ∈ ({x,y} : Finset ℕ) := by rw [w];simp
  exact ⟨s.unique d a (last_in ..) hx u (by simp),s.rev.unique d.symm a (last_in ..) hy v (by simp)⟩

end
end Pairs

end ExplicitCover
