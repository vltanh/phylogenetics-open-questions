module
public import QuartetApprox.TreeWordLocalFamily
public import QuartetApprox.TreeWordLocalCollection
public import QuartetApprox.RootedCandidate
@[expose] public section
namespace QuartetApprox.TreeWordCandidateSoundness
open TreeWordTemplate TreeWordClassData TreeWordLocalCollection

theorem actual_clade {b : Nat} (anchor : Fin b → Nat) (T : Tree Nat) (valid : onLabels b T) :
    clade (rename (anchorLabel anchor) T)=(List.ofFn anchor).toFinset := by
  ext x
  simpa only [mem_clade,List.mem_toFinset] using (actual_labels anchor T valid).mem_iff (a := x)

theorem actual_sub {b : Nat} (n : Nat) (anchor : Fin b → Nat) (hn : ∀ i,anchor i<n)
    (T : Tree Nat) (valid : onLabels b T) : clade (rename (anchorLabel anchor) T)⊆Finset.range n := by
  rw [actual_clade anchor T valid]
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
  exact Finset.mem_range.mpr (hn i)

theorem actual_unique {b : Nat} (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (T : Tree Nat) (valid : onLabels b T) : (labels (rename (anchorLabel anchor) T)).Nodup :=
  (actual_labels anchor T valid).nodup_iff.mpr (List.nodup_ofFn_ofInjective hi)

theorem placement_mem {b : Nat} (anchor : Fin b → Nat) (T : Tree Nat)
    (index : Nat → Fin (edgeNames T).length) (x : Nat) :
    placement anchor T index x∈edgeNames (rename (anchorLabel anchor) T) := by
  rw [edgeNames_rename]
  exact List.mem_map.mpr ⟨edgeAt T (index x),edgeAt_mem T (index x),rfl⟩

/-- Every computed branch produces a tree on exactly the original n taxa;
no true-placement hypothesis is needed for validity. -/
theorem family_valid {b : Nat} (n : Nat) (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (hn : ∀ i,anchor i<n) (T : Tree Nat) (valid : onLabels b T)
    (index : Nat → Fin (edgeNames T).length) (source : List (Request Nat))
    (N : Finset Nat → Tree Nat)
    (good : ∀ e∈edgeNames (rename (anchorLabel anchor) T),
      GoodLocal (rename (anchorLabel anchor) T) (extra n anchor T) (placement anchor T index) source e (N e)) :
    onLabels n (install (fun e => substitute (fun x => .tip (optionDecode x)) (N e)) (rename (anchorLabel anchor) T)) := by
  apply installed_onLabels n (rename (anchorLabel anchor) T) _ rfl (actual_unique anchor hi T valid)
    (actual_sub n anchor hn T valid) (placement anchor T index) (fun x _ => placement_mem anchor T index x)
  intro e he
  exact decoded_tree_labels (N e) _ ((good e he).1.trans (TreeWordLocalInput.vertices_perm _ _ _))

theorem indexed_valid {b : Nat} (n : Nat) (anchor : Fin b → Nat) (hi : Function.Injective anchor)
    (hn : ∀ i,anchor i<n) (T : Tree Nat) (valid : onLabels b T)
    (index : Nat → Fin (edgeNames T).length) (source : List (Request Nat))
    (N : Fin (edgeNames T).length → Tree Nat)
    (good : ∀ i,GoodLocal (rename (anchorLabel anchor) T) (extra n anchor T) (placement anchor T index) source
      (actualEdge anchor T i) (N i)) :
    onLabels n (install (fun e => substitute (fun x => .tip (optionDecode x)) (localFamily anchor T N e))
      (rename (anchorLabel anchor) T)) := by
  exact family_valid n anchor hi hn T valid index source (localFamily anchor T N)
    (localFamily_spec anchor hi T valid N _ good)

end QuartetApprox.TreeWordCandidateSoundness
