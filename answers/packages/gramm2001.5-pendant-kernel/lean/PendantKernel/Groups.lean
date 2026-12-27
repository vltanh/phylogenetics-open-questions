module
public import PendantKernel.Recognition
@[expose] public section
noncomputable section
namespace PendantKernel

theorem rep_mem (g : Finset Nat) (hg : g.Nonempty) : rep g ∈ g := by
  obtain ⟨a, ha⟩ := hg
  have hal : a ∈ g.toList := by simpa using ha
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem hal)
  simpa only [rep, hr, Option.getD_some] using
    (Finset.mem_toList.mp (List.min?_mem hr))

theorem partition_rep_injective (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) {g h : Finset Nat} (hg : g ∈ groups) (hh : h ∈ groups)
    (eqrep : rep g = rep h) : g = h := by
  by_contra hne
  have sep := good.2.2 g hg h hh hne
  have rg := rep_mem g (good.2.1 g hg).1
  have rh := rep_mem h (good.2.1 h hh).1
  rw [← eqrep] at rh
  exact Finset.disjoint_left.mp sep rg rh

theorem mass_rep (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (good : partition V Q groups) (g : Finset Nat) (hg : g ∈ groups) :
    mass groups (rep g) = g.card := by
  classical
  unfold mass
  rw [Finset.sum_eq_single g]
  · simp
  · intro h hh hne
    have hn : rep h ≠ rep g := by
      intro heq
      exact hne (partition_rep_injective V Q groups good hh hg heq)
    simp [hn]
  · intro hn
    exact (hn hg).elim

theorem graft_leaves_set (roots : Nat → Tree) (U : Tree) :
    (leaves (graft roots U)).toFinset =
      (leaves U).toFinset.biUnion (fun i => (leaves (roots i)).toFinset) := by
  induction U with
  | tip i => simp [graft, leaves]
  | fork A B hA hB => simp [graft, leaves, hA, hB, Finset.union_biUnion]

theorem graft_nodup (roots : Nat → Tree) (U : Tree) (nd : (leaves U).Nodup)
    (inner : ∀ i ∈ leaves U, (leaves (roots i)).Nodup)
    (separated : ∀ i ∈ leaves U, ∀ j ∈ leaves U, i ≠ j →
      Disjoint (leaves (roots i)).toFinset (leaves (roots j)).toFinset) :
    (leaves (graft roots U)).Nodup := by
  induction U with
  | tip i => exact inner i (by simp [leaves])
  | fork A B hA hB =>
    have nodup := List.nodup_append.mp nd
    have left (i : Nat) (hi : i ∈ leaves A) : i ∈ leaves (.fork A B) := by simp [leaves, hi]
    have right (i : Nat) (hi : i ∈ leaves B) : i ∈ leaves (.fork A B) := by simp [leaves, hi]
    apply List.nodup_append.mpr
    refine ⟨hA nodup.1 (fun i hi => inner i (left i hi))
      (fun i hi j hj hne => separated i (left i hi) j (left j hj) hne),
      hB nodup.2.1 (fun i hi => inner i (right i hi))
      (fun i hi j hj hne => separated i (right i hi) j (right j hj) hne), ?_⟩
    intro a ha b hb heq
    subst b
    have ha' : a ∈ (leaves (graft roots A)).toFinset := by simpa using ha
    have hb' : a ∈ (leaves (graft roots B)).toFinset := by simpa using hb
    rw [graft_leaves_set] at ha' hb'
    obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp ha'
    obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp hb'
    have hi' : i ∈ leaves A := by simpa using hi
    have hj' : j ∈ leaves B := by simpa using hj
    have hne : i ≠ j := nodup.2.2 i hi' j hj'
    exact Finset.disjoint_left.mp (separated i (left i hi') j (right j hj') hne) hai haj

theorem partition_graft_valid (V : Finset Nat) (Q : Table) (groups : Finset (Finset Nat))
    (roots : Nat → Tree) (U : Tree) (good : partition V Q groups)
    (inputTree : valid (groups.image rep) U)
    (inner : ∀ g ∈ groups, valid g (roots (rep g))) : valid V (graft roots U) := by
  classical
  have find (i : Nat) (hi : i ∈ leaves U) : ∃ g ∈ groups, rep g = i := by
    apply Finset.mem_image.mp
    rw [← inputTree.2]
    simpa using hi
  constructor
  · apply graft_nodup roots U inputTree.1
    · intro i hi
      obtain ⟨g,hg,rfl⟩ := find i hi
      exact (inner g hg).1
    · intro i hi j hj hne
      obtain ⟨g,hg,rfl⟩ := find i hi
      obtain ⟨h,hh,rfl⟩ := find j hj
      rw [(inner g hg).2, (inner h hh).2]
      apply good.2.2 g hg h hh
      intro heq
      exact hne (congrArg rep heq)
  · rw [graft_leaves_set, inputTree.2, Finset.image_biUnion]
    calc
      _ = groups.biUnion id := by
        apply Finset.biUnion_congr rfl
        intro g hg
        exact (inner g hg).2
      _ = V := good.1

end PendantKernel
