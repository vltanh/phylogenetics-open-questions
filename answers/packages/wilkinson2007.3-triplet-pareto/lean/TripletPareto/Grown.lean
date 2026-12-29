module

public import TripletPareto.Examples
public import TripletPareto.Refinement

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

variable {r : Nat} {t : Tree}

theorem copies_show (ht : t ∈ examples) (i j : Fin r) (x : Fin 5) :
    Shows (grown r t) (.inr i) (.inr j) (.inl x) := by
  refine ⟨_,.inl ⟨singleton 5,finite_full _ ht _,rfl⟩,?_,?_,?_⟩
  · exact (bits_single _ _).mpr rfl
  · exact (bits_single _ _).mpr rfl
  exact fun h => original_ne x ((bits_single _ _).mp h).symm

theorem prefix_show (t : Tree) {i j k : Fin r} (a : i < k) (b : j < k) :
    Shows (grown r t) (.inr i) (.inr j) (.inr k) := by
  refine ⟨_,.inr ⟨if i ≤ j then j else i,rfl⟩,?_,?_,?_⟩
  all_goals simp only [cloneBlock]; split <;> omega

theorem twins {x y : Label r} (xy : x ≠ y) (e : forget x = forget y) :
    ∃ i j, x = .inr i ∧ y = .inr j := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have h : x.val = y.val := congrArg (@Fin.val 6) e
      exact (xy (congrArg Sum.inl (Fin.ext h))).elim
    | inr y => exact (original_ne x e).elim
  | inr x =>
    cases y with
    | inl y => exact (original_ne y e.symm).elim
    | inr y => exact ⟨x,y,rfl,rfl⟩

/-- `lem:binary` The input and witness hierarchies remain binary after substituting a common caterpillar. -/
theorem grown_binary (ht : t ∈ examples) (r : Nat) : Binary (grown r t) := by
  refine ⟨extend_cluster ht r,?_⟩
  intro x y z xy xz yz
  by_cases a : forget x = forget y
  · obtain ⟨i,j,rfl,rfl⟩ := twins xy a
    cases z with
    | inl z => exact .inl (copies_show ht i j z)
    | inr k =>
      simp only [ne_eq,Sum.inr.injEq] at xy xz yz
      by_cases u : i < k ∧ j < k
      · exact .inl (prefix_show _ u.1 u.2)
      by_cases v : i < j ∧ k < j
      · exact .inr (.inl (prefix_show _ v.1 v.2))
      exact .inr (.inr (prefix_show _ (by omega) (by omega)))
  by_cases b : forget x = forget z
  · obtain ⟨i,j,rfl,rfl⟩ := twins xz b
    cases y with
    | inl y => exact .inr (.inl (copies_show ht i j y))
    | inr y => exact (a rfl).elim
  by_cases c : forget y = forget z
  · obtain ⟨i,j,rfl,rfl⟩ := twins yz c
    cases x with
    | inl x => exact .inr (.inr (copies_show ht i j x))
    | inr x => exact (a rfl).elim
  rw [root_restrict ht a b c,root_restrict ht b a (Ne.symm c),
    root_restrict ht c (Ne.symm a) (Ne.symm b)]
  exact finite_binary _ ht _ _ _ a b c

/-- `lem:copy` Keeping any one copy recovers precisely the original resolutions on those six labels. -/
theorem copy_display (ht : t ∈ examples) (i : Fin r) (q : Triple)
    (d : q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2) :
    Restricts (grown r t) (sectionAt i) q ↔ Displays t q := by
  unfold Restricts
  rw [root_restrict ht (by simpa only [forget_section] using d.1)
    (by simpa only [forget_section] using d.2.1)
    (by simpa only [forget_section] using d.2.2),forget_section,forget_section,forget_section]

theorem pair_mem (i j : Fin r) (e : i < j) (x : Fin 5) :
    (.inr i,.inr j,.inl x) ∈ extra r :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩,
      List.mem_append_left _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)⟩⟩

theorem prefix_mem (i j k : Fin r) (e : i < j) (v : j < k) :
    (.inr i,.inr j,.inr k) ∈ extra r :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true e⟩,
      List.mem_append_right _ (List.mem_map.mpr
        ⟨k,List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true v⟩,rfl⟩)⟩⟩

/-- `lem:extra` Every listed triple with several copies is common to the inputs and the witness. -/
theorem extra_display (ht : t ∈ examples) (r : Nat) :
    ∀ q ∈ extra r, recorded (grown r t) q := by
  intro q h
  simp only [extra,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_append,List.mem_map] at h
  obtain ⟨i,_,j,⟨_,ij⟩,⟨x,_,rfl⟩|⟨k,⟨_,jk⟩,rfl⟩⟩ := h
  · exact copies_show ht i j x
  exact prefix_show _ (by omega : i < k) jk

end
end TripletPareto
