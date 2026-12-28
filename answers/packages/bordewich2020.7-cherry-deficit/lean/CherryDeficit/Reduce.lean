module
public import CherryDeficit.Fit
@[expose] public noncomputable section
namespace CherryDeficit
open List CherryDeficit.Tree
variable {ι V C : Type} [Fintype ι] [Fintype V] [Fintype C]

open Classical in
theorem tests_all (E : ι → ι → Prop) (Q : Tree → Prop) :
    (∀ t ∈ tests E, Q t) ↔
    Q (fork (.leaf 0) (pendants (indices ι))) ∧
    (∀ i : ι, Q (fork (joined i) (pendants ((indices ι).erase i))) ∧
      Q (fork (apart i) (pendants ((indices ι).erase i)))) ∧
    ∀ i j, E i j → Q (fork (arrow i j) (pendants (((indices ι).erase i).erase j))) := by
  simp [tests,Finset.mem_biUnion]
  intro _
  constructor
  · intro h
    exact ⟨fun i => ⟨h _ i (.inl rfl),h _ i (.inr (.inl rfl))⟩,
      fun i j e => h _ i (.inr (.inr ⟨j,e,rfl⟩))⟩
  rintro ⟨b,d⟩
  rintro t i (rfl|rfl|⟨j,e,rfl⟩)
  · exact (b i).1
  · exact (b i).2
  exact d i j e

theorem enough_tests (E : ι → ι → Prop) [Nonempty ι] : 3 ≤ (tests E).card := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let s := pendants ((indices ι).erase i)
  let a := fork (.leaf 0) (pendants (indices ι))
  let b := fork (joined i) s
  let d := fork (apart i) s
  have all := (tests_all E fun t => t ∈ tests E).mp (fun _ h => h)
  have u : ({a,b,d} : Finset Tree) ⊆ tests E := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨all.1,(all.2.1 i)⟩
  have n : ({a,b,d} : Finset Tree).card = 3 := by
    simp [a,b,d,apart,joined]
  exact n ▸ Finset.card_le_card u

def paired (s : List ι) := s.flatMap fun i => [left i,right i]

theorem paired_labels (s : List ι) : (labels (pendants s)).Perm (1 :: paired s) := by
  induction s with
  | nil => exact Perm.refl _
  | cons i s ih =>
    change (labels (pendants s) ++ [left i,right i]).Perm (1 :: left i :: right i :: paired s)
    exact (ih.append_right _).trans ((perm_append_comm).cons _)

theorem paired_perm {s t : List ι} (p : s.Perm t) : (paired s).Perm (paired t) :=
  p.flatMap_right _

theorem paired_mem (s : List ι) (v) :
    v ∈ paired s ↔ ∃ i ∈ s, v = left i ∨ v = right i := by simp [paired]

theorem paired_nd {s : List ι} (nd : s.Nodup) : (paired s).Nodup := by
  induction s with
  | nil => simp [paired]
  | cons i s ih =>
    obtain ⟨m,n⟩ := nodup_cons.mp nd
    change ([left i,right i] ++ paired s).Nodup
    rw [nodup_append]
    refine ⟨by simp,ih n,?_⟩
    intro v hv w hw e
    subst w
    obtain ⟨j,mj,a⟩ := (paired_mem ..).mp hw
    simp at hv
    rcases hv with rfl|rfl <;> rcases a with a|a
    · exact m ((l_inj a).symm ▸ mj)
    · exact lr _ _ a
    · exact rl _ _ a
    exact m ((r_inj a).symm ▸ mj)

theorem full_taxa : On (taxa ι) (fork (leaf 0) (pendants (indices ι))) := by
  constructor
  · simp only [labels,singleton_append,nodup_cons]
    have := (paired_labels (indices ι))
    have h : (1 :: paired (indices ι)).Nodup :=
      nodup_cons.mpr ⟨by simp [paired_mem,eq_comm],paired_nd (indices_nd ι)⟩
    exact ⟨by simp [pendants_mem,eq_comm],this.nodup_iff.mpr h⟩
  ext x
  simp [labels,pendants_mem,taxa]
  grind

theorem full_test {E : ι → ι → Prop} (simple : ∀ i, ¬ E i i) :
    ∀ t ∈ tests E, On (taxa ι) t := by
  classical
  refine (tests_all E (On (taxa ι))).mpr ?_
  refine ⟨full_taxa,?_,?_⟩
  all_goals
    have transfer {s : List ι} {t : Tree}
        (eq : (labels t ++ 1 :: paired s).Perm (0 :: 1 :: paired (indices ι))) :
        On (taxa ι) (fork t (pendants s)) := by
      have v : (labels (fork t (pendants s))).Perm (labels (fork (leaf 0) (pendants (indices ι)))) := by
        simp only [labels,singleton_append]
        exact ((paired_labels s).append_left _).trans (eq.trans ((paired_labels _).symm.cons _))
      exact ⟨v.nodup_iff.mpr full_taxa.1,by rw [←(full_taxa (ι:=ι)).2];ext;simpa using v.mem_iff⟩
  · intro i
    have z := paired_perm (perm_cons_erase (indices_mem i))
    change (paired (indices ι)).Perm (left i :: right i :: paired ((indices ι).erase i)) at z
    constructor
    · apply transfer
      simp only [joined,pairTree,labels,cons_append]
      exact Perm.cons _ ((perm_middle (l₁:=[left i,right i])).trans (z.symm.cons _))
    apply transfer
    exact Perm.cons _ ((perm_middle (l₁:=[right i,left i])).trans
      (((Perm.swap _ _ _).trans z.symm).cons _))
  intro i j edge
  have ne : j ≠ i := by rintro rfl; exact simple _ edge
  have m := (indices_nd ι).mem_erase_iff.mpr ⟨ne,indices_mem _⟩
  have z := paired_perm ((perm_cons_erase (indices_mem i)).trans ((perm_cons_erase m).cons i))
  change (paired (indices ι)).Perm (left i :: right i :: left j :: right j ::
    paired (((indices ι).erase i).erase j)) at z
  apply transfer
  exact Perm.cons _ ((perm_middle (l₁:=[right i,left j,right j,left i])).trans
    (((perm_middle (l₁:=[right i,left j,right j])).trans z.symm).cons _))

theorem diagram_reduction (E : ι → ι → Prop) :
    twoAcyclic E ↔ ∃ D, Valid (taxa (Copy ι)) D ∧ ∀ t ∈ tests (parallel E), Matches D t := by
  constructor
  · rintro ⟨c,r,rise⟩
    let a := fun i : Copy ι => c i.2
    let b := fun i : Copy ι => r i.2
    exact ⟨build a b,build_valid a b,(tests_all ..).mpr
      (check_drawing a b (E:=parallel E) (fun i j g e => rise _ _ g.2 e))⟩
  rintro ⟨D,valid,ok⟩
  exact extract E D valid ((tests_all ..).mp ok)

theorem formula_diagram (f : Formula V C) :
    sat f ↔ ∃ D, Valid (taxa (Copy (Node V C))) D ∧
      ∀ t ∈ tests (parallel (circuit f)), Matches D t :=
  (circuit_iff f).trans (diagram_reduction _)

end CherryDeficit
