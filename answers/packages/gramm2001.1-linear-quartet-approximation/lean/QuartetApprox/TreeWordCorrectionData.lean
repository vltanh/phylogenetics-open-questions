module
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.TreeWordCorrection
open WordProgram
variable {K : Nat}
abbrev EditSource (K : Nat) := Fin (K+1) × Fin (K+1)

structure Layout (K : Nat) where
  query : Fin (K+1)
  location : Fin (K+1)
  scratch : Fin 3 → Fin (K+1)

def writes (l : Layout K) : Finset (Fin (K+1)) :=
  insert l.location (Finset.univ.image l.scratch)

structure WellFormed (l : Layout K) (sources : List (EditSource K)) : Prop where
  scratch_injective : Function.Injective l.scratch
  location_scratch : ∀ i,l.location≠l.scratch i
  query_clean : l.query∉writes l
  sources_clean : ∀ e∈sources,e.1∉writes l ∧ e.2∉writes l

def SourceWords (sources : List (EditSource K)) (edits : List (Nat×Nat)) (r : RegisterFile K) : Prop :=
  List.Forall₂ (fun source edit => r source.1=List.replicate edit.1 true ∧
    r source.2=List.replicate edit.2 true) sources edits

/-- Original edit priority: the first matching entry wins. -/
def result (x old : Nat) (edits : List (Nat×Nat)) : Nat :=
  edits.foldr (fun edit old => if x=edit.1 then edit.2 else old) old

@[simp] theorem result_nil (x old : Nat) : result x old []=old := rfl
@[simp] theorem result_cons (x old : Nat) (edit : Nat×Nat) (edits : List (Nat×Nat)) :
    result x old (edit::edits)=if x=edit.1 then edit.2 else result x old edits := rfl

theorem clean_ne_location {l : Layout K} {i : Fin (K+1)} (h : i∉writes l) : i≠l.location := by
  intro he; subst i; simp [writes] at h

theorem clean_ne_scratch {l : Layout K} {i : Fin (K+1)} (h : i∉writes l) (j : Fin 3) : i≠l.scratch j := by
  intro he; subst i
  exact h (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩))

theorem WellFormed.tail {l : Layout K} {source : EditSource K} {sources : List (EditSource K)}
    (h : WellFormed l (source::sources)) : WellFormed l sources :=
  ⟨h.scratch_injective,h.location_scratch,h.query_clean,fun e he => h.sources_clean e (List.mem_cons_of_mem source he)⟩

theorem SourceWords.frame {l : Layout K} {sources : List (EditSource K)} {edits : List (Nat×Nat)}
    {r final : RegisterFile K} (h : SourceWords sources edits r)
    (clean : ∀ e∈sources,e.1∉writes l ∧ e.2∉writes l) (frame : StreamFrame (writes l) final r) :
    SourceWords sources edits final := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons e data es ds head tail ih =>
    exact List.Forall₂.cons ⟨(frame e.1 (clean e (by simp)).1).trans head.1,
      (frame e.2 (clean e (by simp)).2).trans head.2⟩
      (ih (fun e he => clean e (List.mem_cons_of_mem _ he)))

def compareSlots (l : Layout K) (source : EditSource K) : Fin 5 → Fin (K+1) :=
  ![l.query,source.1,l.scratch 0,l.scratch 1,l.scratch 2]
def copySlots (l : Layout K) (source : EditSource K) : Fin 3 → Fin (K+1) :=
  ![source.2,l.location,l.scratch 2]

def comparedStep (l : Layout K) (source : EditSource K) :=
  compareGuard (compareSlots l source) .eq (copyProgram (copySlots l source)) (haltProgram K)

/-- The register-alias branch is a fixed controller choice. Equal query
registers necessarily store equal unary numbers, so no tape test is needed. -/
def stepProgram (l : Layout K) (source : EditSource K) :=
  chooseProgram (copyProgram (copySlots l source)) (comparedStep l source) (decide (l.query=source.1))

def output (l : Layout K) (source : EditSource K) (x y : Nat) (r : RegisterFile K) :=
  if l.query=source.1 then copyRegisters (copySlots l source) r
  else
    let compared := UnaryCompare.compareRegisters (compareSlots l source) x y r
    if x=y then copyRegisters (copySlots l source) compared else compared

end QuartetApprox.TreeWordCorrection
