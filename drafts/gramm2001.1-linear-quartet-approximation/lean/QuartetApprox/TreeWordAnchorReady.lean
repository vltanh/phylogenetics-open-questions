module
public import QuartetApprox.TreeWordAnchorCalls
@[expose] public section
namespace QuartetApprox.TreeWordAnchor
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def prepReads : Finset (Fin 66) :=
  ((Finset.univ : Finset (Fin 20)).filter (fun i => i≠0 ∧ i≠2 ∧ i≠3)).image
    (fun i => candidateSlots (AnchorCandidateMachine.inputSlots i))
def cleanReads : Finset (Fin 66) := (TreeWordScoreLoops.setupReads.erase 15).image scoreSlots
def readyReads : Finset (Fin 66) := cleanReads∪prepReads∪{45}
def Ready (n : Nat) (r : Registers) : Prop := QueryClean r ∧ PrepSmall n r ∧ r 45=[]

theorem Ready.frame (n : Nat) (reference final : Registers) (h : Ready n reference)
    (same : ∀ j∈readyReads,final j=reference j) : Ready n final := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have hj : scoreSlots i∈readyReads := Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
    rw [same _ hj]
    exact h.1 i hi
  · intro i hi0 hi2 hi3
    have hj : candidateSlots (AnchorCandidateMachine.inputSlots i)∈readyReads := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi0,hi2,hi3⟩,rfl⟩))
    rw [same _ hj]
    exact h.2.1 i hi0 hi2 hi3
  · rw [same 45 (by simp [readyReads])]
    exact h.2.2

theorem ready_copy_safe :
    (∀ j∈readyReads,j≠candidateCopySlots 1 ∧ j≠candidateCopySlots 2) ∧
    (∀ j∈readyReads,j≠profileCopySlots 1 ∧ j≠profileCopySlots 2) := by decide

theorem Ready.copy (n : Nat) (r : Registers) (h : Ready n r) (slot : Fin 3 → Fin 66)
    (safe : ∀ j∈readyReads,j≠slot 1 ∧ j≠slot 2) : Ready n (copyRegisters slot r) := by
  apply Ready.frame n r _ h
  intro j hj
  exact copyRegisters_frame slot r j (safe j hj).1 (safe j hj).2

theorem prep_outside_score : (∀ i : Fin 20,i≠0 → i≠2 → i≠3 →
    ¬∃ j,scoreSlots j=candidateSlots (AnchorCandidateMachine.inputSlots i)) ∧
    (¬∃ j,scoreSlots j=(45 : Fin 66)) := by decide

theorem ready_outside_minimum : ∀ j∈readyReads,
    ¬∃ i∈TreeWordMinimum.writes,minimumSlots i=j := by decide

def evalProtected : Finset (Fin 66) := {32,33,34,35,36,64,65}
def bodyProtected : Finset (Fin 66) := {34,35,36,64,65}

theorem protected_copy_safe :
    (∀ j∈evalProtected,j≠candidateCopySlots 1 ∧ j≠candidateCopySlots 2) ∧
    (∀ j∈evalProtected,j≠profileCopySlots 1 ∧ j≠profileCopySlots 2) := by decide

theorem protected_candidate_safe : ∀ j∈evalProtected,j=36 ∨ ¬∃ i,candidateSlots i=j := by decide
theorem protected_score_safe : ∀ j∈evalProtected,¬∃ i,scoreSlots i=j := by decide
theorem protected_minimum_safe : ∀ j∈bodyProtected,¬∃ i∈TreeWordMinimum.writes,minimumSlots i=j := by decide

theorem evaluate_preserves_ready (n : Nat) (reference final : Registers)
    (old : Ready n reference) (clean : QueryClean final)
    (same : ∀ j : Fin 66,(¬∃ i,scoreSlots i=j) → final j=reference j) : Ready n final := by
  refine ⟨clean,?_,?_⟩
  · intro i hi0 hi2 hi3
    rw [same _ (prep_outside_score.1 i hi0 hi2 hi3)]
    exact old.2.1 i hi0 hi2 hi3
  · rw [same _ prep_outside_score.2]
    exact old.2.2

theorem minimum_preserves_ready (n : Nat) (reference final : Registers) (old : Ready n reference)
    (same : ∀ j : Fin 66,(¬∃ i∈TreeWordMinimum.writes,minimumSlots i=j) → final j=reference j) :
    Ready n final := Ready.frame n reference final old (fun j hj => same j (ready_outside_minimum j hj))

end QuartetApprox.TreeWordAnchor
