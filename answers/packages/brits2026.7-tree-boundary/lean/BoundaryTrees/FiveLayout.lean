module

public import BoundaryTrees.Examples
public import BoundaryTrees.Translation

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

def starBase : TreeSplits Taxon 4 where
  sides := tips
  nonempty := by decide
  noAnchor := by decide
  compatible := by decide
  terminalSplit := by decide

def clustered : TreeSplits Taxon 4 where
  sides := insert around tips
  nonempty := by decide
  noAnchor := by decide
  compatible := by decide
  terminalSplit := by decide

def sunSplits (i : Fin sun.n) := insert (canonical 4 (sun.left i))
  (insert (canonical 4 (sun.right i)) tips)

def sunRefine (i : Fin sun.n) : TreeSplits Taxon 4 where
  sides := sunSplits i
  nonempty := by fin_cases i <;> decide
  noAnchor := by fin_cases i <;> decide
  compatible := by fin_cases i <;> decide
  terminalSplit := by fin_cases i <;> decide

def sunLayout : Layout Taxon 4 where
  base := starBase
  count := 1
  cycle := fun _ => sun
  hubs := by decide
  localCuts := by
    intro _ s h
    change s ∈ tips at h
    simp only [tips,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> unfold Cycle.confined Cycle.samePort <;> decide
  localCycles := fun _ _ n => False.elim (n (Subsingleton.elim _ _))
  refine := by
    intro k
    refine ⟨sunRefine (k 0),fun s h => mem_insert_of_mem (mem_insert_of_mem h),?_⟩
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact ⟨mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _)⟩

def triLayout : Layout Taxon 4 where
  base := clustered
  count := 1
  cycle := fun _ => triangle
  hubs := by decide
  localCuts := by
    intro _ s h
    change s ∈ insert around tips at h
    simp only [tips,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Cycle.confined Cycle.samePort <;> decide
  localCycles := fun _ _ n => False.elim (n (Subsingleton.elim _ _))
  refine := by
    intro k
    exact ⟨clustered,Subset.rfl,fun i =>
      (by decide : ∀ j : Fin triangle.n, canonical 4 (triangle.left j) ∈ clustered.sides ∧
        canonical 4 (triangle.right j) ∈ clustered.sides) (k i)⟩

end
end BoundaryTrees
