module
public import QuartetApprox.TreeWordClassesLeaf
public import QuartetApprox.TreeWordClassAt
public import QuartetApprox.MachineWordRangeProgram
@[expose] public section
namespace QuartetApprox.TreeWordClasses
open WordProgram
open TreeWordRelabel (unary)

def classPrefix (f : Nat → Fin 3) (count : Nat) : List Bool :=
  encodeWords (((List.range count).map f).map (fun c => unary c.val))

@[simp] theorem classPrefix_zero (f : Nat → Fin 3) : classPrefix f 0=[] := rfl

theorem classPrefix_succ (f : Nat → Fin 3) (count : Nat) :
    classPrefix f (count+1)=classPrefix f count++encodeWord (unary (f count).val) := by
  simp only [classPrefix,List.range_succ,List.map_append,List.map_cons,List.map_nil,
    encodeWords_append,encodeWords_cons,encodeWords_nil,List.append_nil]

theorem classPrefix_reverse_succ (f : Nat → Fin 3) (count : Nat) :
    (classPrefix f (count+1)).reverse=classBits (f count)++(classPrefix f count).reverse := by
  rw [classPrefix_succ,List.reverse_append]
  rfl

theorem classPrefix_length (f : Nat → Fin 3) (count : Nat) : (classPrefix f count).length≤5*count := by
  induction count with
  | zero => simp
  | succ count ih =>
    have h := classBits_length (f count)
    simp only [classBits,List.length_reverse] at h
    rw [classPrefix_succ,List.length_append]
    omega

structure LoopWellFormed {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1)) : Prop where
  injective : Function.Injective slot
  outside_saved : ∀ i j,slot i≠l.saved j
  outside_prefix : ∀ i j,slot i≠l.slot j

def LoopProtected {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1)) (j : Fin (K+1)) : Prop :=
  Protected l j ∧ j≠l.current ∧ j≠l.acc ∧ j≠slot 1 ∧ j≠slot 2

def LoopFrame {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1)) (final reference : RegisterFile K) : Prop :=
  ∀ j,LoopProtected l slot j → final j=reference j

def LoopSources {K b : Nat} (l : Layout K b) (slot : Fin 3 → Fin (K+1))
    (sources : List (TreeWordCorrection.EditSource K)) : Prop :=
  ∀ s∈sources,LoopProtected l slot s.1 ∧ LoopProtected l slot s.2

theorem LoopWellFormed.current_ne {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    (h : LoopWellFormed l slot) (i : Fin 3) : l.current≠slot i := (h.outside_saved i (.inl 1)).symm

theorem LoopWellFormed.acc_ne {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    (h : LoopWellFormed l slot) (i : Fin 3) : l.acc≠slot i := (h.outside_saved i (.inl 6)).symm

theorem LoopWellFormed.protected {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    (h : LoopWellFormed l slot) (i : Fin 3) : Protected l (slot i) :=
  ⟨h.outside_saved i (.inl 2),h.outside_saved i (.inl 3),h.outside_prefix i⟩

theorem loopProtected_core {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    (h : WellFormed l) (g : LoopWellFormed l slot) (i : Fin 7)
    (h1 : i≠1) (h2 : i≠2) (h3 : i≠3) (h6 : i≠6) : LoopProtected l slot (l.core i) :=
  ⟨h.protected_core i h2 h3,h.core_ne i 1 h1,h.core_ne i 6 h6,
    (g.outside_saved 1 (.inl i)).symm,(g.outside_saved 2 (.inl i)).symm⟩

theorem loopProtected_anchor {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    (h : WellFormed l) (g : LoopWellFormed l slot) (i : Fin b) : LoopProtected l slot (l.anchor i) :=
  ⟨h.protected_anchor i,h.anchor_core_ne i 1,h.anchor_core_ne i 6,
    (g.outside_saved 1 (.inr i)).symm,(g.outside_saved 2 (.inr i)).symm⟩

theorem loopSources_protected {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    {sources : List (TreeWordCorrection.EditSource K)} (safe : LoopSources l slot sources) : SourcesProtected l sources :=
  fun s hs => ⟨(safe s hs).1.1,(safe s hs).2.1⟩

theorem loopSourceWords_frame {K b : Nat} {l : Layout K b} {slot : Fin 3 → Fin (K+1)}
    (sources : List (TreeWordCorrection.EditSource K)) (edits : List (Nat×Nat))
    (reference final : RegisterFile K) (safe : LoopSources l slot sources)
    (data : TreeWordCorrection.SourceWords sources edits reference) (frame : LoopFrame l slot final reference) :
    TreeWordCorrection.SourceWords sources edits final := by
  induction data with
  | nil => exact List.Forall₂.nil
  | @cons source edit sources edits hhead htail ih =>
    have hp := safe source List.mem_cons_self
    exact List.Forall₂.cons ⟨(frame source.1 hp.1).trans hhead.1,(frame source.2 hp.2).trans hhead.2⟩
      (ih (by intro s hs; exact safe s (List.mem_cons_of_mem _ hs)))

end QuartetApprox.TreeWordClasses
