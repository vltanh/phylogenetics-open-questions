module

public import ExplicitCover.PairMode

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

namespace Pairs
noncomputable section
open scoped Classical

variable {T U V : Tree} {F C : Family} {k x y z : ℕ} {A : Finset ℕ} {o : Orientation}

abbrev Rows (k : ℕ) := Fin k → Orientation

def Good (T : Tree) (F : Family) (R : Rows k) :=
  ∀ A ∈ F, A ⊆ T.leaves → ∃ i, Extends (R i) (T.profile A false)

def below (R : Rows k) (d : Bool) : Rows k := fun i => shift [d] (R i)

abbrev out (T : Tree) (R : Rows k) := fun i => lastLeaf T (R i)

abbrev L (U : Tree) (R : Rows k) := out U (below R false)
abbrev Rgt (V : Tree) (R : Rows k) := out V (below R true)

def Filtered (T : Tree) (F : Family) (m : Finset ℕ → Bool)
    (Z : Fin k → ℕ) (R : Rows k) :=
  ∀ A ∈ F, A ⊆ T.leaves → ∃ i,
    Extends (R i) (T.profile A false) ∧ (m A = true → Z i ∈ A)

lemma filtered_parts (h : (fork U V).labels.Nodup) (p : OnlyPairs F) (R : Rows k)
    (m : Finset ℕ → Bool) (Z : Fin k → ℕ) :
    Filtered (fork U V) F m Z R ↔
      Filtered U F m Z (below R false) ∧ Filtered V F m Z (below R true) ∧
      ∀ A ∈ crossing U V F, ∃ i, A = {L U R i,Rgt V R i} ∧ (m A = true → Z i ∈ A) := by
  have d := (nodup.mp h).2.2
  have s := cross_split d p
  have left (A : Finset ℕ) (ha : A ∈ F) (hs : A ⊆ U.leaves) (i : Fin k) :
      Extends (R i) ((fork U V).profile A false) ↔
      Extends (below R false i) (U.profile A false) := by
    have a := Target.active (T := U) ⟨p.nonempty ha,hs⟩
    rw [extends_left a (disjoint_iff_inter_eq_empty.mp (d.symm.mono_right hs))]
    simp [below]
  have right (A : Finset ℕ) (hs : A ⊆ V.leaves) (i : Fin k) :
      Extends (R i) ((fork U V).profile A false) ↔
      Extends (below R true i) (V.profile A false) := by
    rw [extends_right (disjoint_iff_inter_eq_empty.mp (d.mono_right hs))]
    simp [below]
  constructor
  · intro cver
    refine ⟨fun A a b => ?_,fun A a b => ?_,fun A a => ?_⟩
    · obtain ⟨i,w,z⟩ := cver A a (by rw [fork_leaves];exact b.trans subset_union_left)
      exact ⟨i,(left A a b i).mp w,z⟩
    · obtain ⟨i,w,z⟩ := cver A a (by rw [fork_leaves];exact b.trans subset_union_right)
      exact ⟨i,(right A b i).mp w,z⟩
    obtain ⟨b,c,_⟩ := mem_filter.mp a
    obtain ⟨i,w,z⟩ := cver A b c
    exact ⟨i,(cross_iff h s a false).mp w,z⟩
  rintro ⟨l,r,e⟩ A a b
  by_cases u : A ⊆ U.leaves
  · obtain ⟨i,w,y⟩ := l _ a u
    exact ⟨i,(left A a u i).mpr w,y⟩
  by_cases v : A ⊆ V.leaves
  · obtain ⟨i,w,y⟩ := r _ a v
    exact ⟨i,(right A v i).mpr w,y⟩
  have z : A ∈ crossing U V F := by
    refine mem_filter.mpr ⟨a,b,?_,?_⟩
    · intro ha
      apply v
      intro x hx
      have m := b hx
      rw [fork_leaves] at m
      exact (mem_union.mp m).resolve_left (fun q =>
        disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr ha) q hx)
    intro ha
    apply u
    intro x hx
    have m := b hx
    rw [fork_leaves] at m
    exact (mem_union.mp m).resolve_right (fun q =>
      disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr ha) q hx)
  obtain ⟨i,w,y⟩ := e A z
  exact ⟨i,(cross_iff h s z false).mpr w,y⟩

lemma cross_rows (h : (fork U V).labels.Nodup) (p : OnlyPairs F) (R : Rows k) :
    Good (fork U V) F R ↔
      Good U F (below R false) ∧ Good V F (below R true) ∧
      ∀ A ∈ crossing U V F, ∃ i, A = {L U R i,Rgt V R i} := by
  simpa [Filtered,Good] using filtered_parts h p R (fun _ => false) (fun _ => 0)

lemma Good.tip (p : OnlyPairs F) (x : ℕ) (R : Rows k) : Good (.tip x) F R := by
  intro A a b
  have le := card_le_card b
  rw [p _ a,tip_leaves,card_singleton] at le
  omega

lemma Good.reindex {R : Rows k} (h : Good T F R) (s : Equiv.Perm (Fin k)) :
    Good T F (R ∘ s) := by
  intro A a b
  obtain ⟨i,w⟩ := h A a b
  exact ⟨s.symm i,by simpa using w⟩

lemma rows_iff (h : T.labels.Nodup) (d : ∀ A ∈ F, Target T A) (k : ℕ) :
    Coverable T F k ↔ ∃ R : Rows k, Good T F R := by
  rw [Proof.coverable_iff_colorable _ h _ d]
  refine (color_iff_orient (F := F) (k := k) (req := fun A => T.profile A false)).trans ?_
  constructor
  · rintro ⟨r,u⟩
    refine ⟨fun i => r i.val,fun A a _ => ?_⟩
    obtain ⟨i,m,w⟩ := u A a
    exact ⟨⟨i,m⟩,w⟩
  rintro ⟨R,w⟩
  refine ⟨fun i => if p : i < k then R ⟨i,p⟩ else fun _ => false,fun A a => ?_⟩
  obtain ⟨i,z⟩ := w A a (d A a).2
  exact ⟨i.val,i.isLt,by simpa [i.isLt] using z⟩

end
end Pairs

end ExplicitCover
