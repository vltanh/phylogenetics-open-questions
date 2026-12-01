module
public import QuartetApprox.TreeWordCandidateClock
public import QuartetApprox.TreeWordRootedScoreCall
public import QuartetApprox.TreeWordEnumerate
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses
set_option maxRecDepth 12000
set_option synthInstance.maxSize 60000

def width (b R : Nat) := b+2*R
def registers (b R : Nat) := 100+3*width b R
def slot (b R : Nat) (i : Fin 32) : Fin (registers b R+1) := ⟨i.val,by unfold registers width; omega⟩
def minimumSlot (b R : Nat) (i : Fin 44) : Fin (registers b R+1) := ⟨i.val,by unfold registers width; omega⟩
def coreAddress : Fin 7 → Nat := ![44,46,47,48,49,50,51]
def saved (b R : Nat) : Fin 7 ⊕ Fin b → Fin (registers b R+1)
  | .inl i => ⟨coreAddress i,by fin_cases i <;> simp [coreAddress,registers,width] <;> omega⟩
  | .inr i => ⟨56+i.val,by unfold registers width; have hi := i.isLt; omega⟩
def layout (b R : Nat) : TreeWordClasses.Layout (registers b R) b := ⟨slot b R,saved b R⟩
def loop (b R : Nat) (i : Fin 3) : Fin (registers b R+1) :=
  ⟨![45,52,53] i,by fin_cases i <;> simp [registers,width] <;> omega⟩
def localBuffer (b R : Nat) : Fin (registers b R+1) := ⟨54,by unfold registers width; omega⟩
def anchorBuffer (b R : Nat) : Fin (registers b R+1) := ⟨55,by unfold registers width; omega⟩
def edgeBound (b R : Nat) : Fin (registers b R+1) :=
  ⟨56+width b R,by unfold registers width; omega⟩

@[simp] theorem slot_val (b R : Nat) (i : Fin 32) : (slot b R i).val=i.val := rfl
@[simp] theorem minimumSlot_val (b R : Nat) (i : Fin 44) : (minimumSlot b R i).val=i.val := rfl
@[simp] theorem core_val (b R : Nat) (i : Fin 7) : ((layout b R).core i).val=coreAddress i := rfl
@[simp] theorem anchor_val (b R : Nat) (i : Fin b) : ((layout b R).anchor i).val=56+i.val := rfl
@[simp] theorem loop_val (b R : Nat) (i : Fin 3) : (loop b R i).val=![45,52,53] i := rfl

theorem slot_injective (b R : Nat) : Function.Injective (slot b R) := by
  intro i j he; exact Fin.ext (congrArg (fun x : Fin (registers b R+1) => x.val) he)
theorem minimumSlot_injective (b R : Nat) : Function.Injective (minimumSlot b R) := by
  intro i j he; exact Fin.ext (congrArg (fun x : Fin (registers b R+1) => x.val) he)
theorem coreAddress_injective : Function.Injective coreAddress := by decide
theorem coreAddress_bounds (i : Fin 7) : 44≤coreAddress i ∧ coreAddress i≤51 := by fin_cases i <;> decide

theorem layout_valid (b R : Nat) : TreeWordClasses.WellFormed (layout b R) := by
  refine ⟨slot_injective b R,?_,?_⟩
  · intro a c he
    have hv := congrArg Fin.val he
    cases a with
    | inl i =>
      cases c with
      | inl j => exact congrArg Sum.inl (coreAddress_injective hv)
      | inr j =>
        change coreAddress i=56+j.val at hv
        have hb := coreAddress_bounds i
        omega
    | inr i =>
      cases c with
      | inl j =>
        change 56+i.val=coreAddress j at hv
        have hb := coreAddress_bounds j
        omega
      | inr j =>
        apply congrArg Sum.inr
        apply Fin.ext
        change 56+i.val=56+j.val at hv
        omega
  · intro a j he
    have hv := congrArg Fin.val he
    cases a with
    | inl i =>
      change coreAddress i=j.val at hv
      have hb := coreAddress_bounds i
      have hj := j.isLt
      omega
    | inr i =>
      change 56+i.val=j.val at hv
      have hj := j.isLt
      omega

theorem loop_valid (b R : Nat) : LoopWellFormed (layout b R) (loop b R) := by
  refine ⟨?_,?_,?_⟩
  · intro i j he
    have hv := congrArg Fin.val he
    fin_cases i <;> fin_cases j <;> first | rfl | simp [loop] at hv
  · intro i j he
    have hv := congrArg Fin.val he
    cases j with
    | inl j => fin_cases i <;> fin_cases j <;> simp [loop,layout,saved,coreAddress] at hv
    | inr j =>
      change ![45,52,53] i=56+j.val at hv
      fin_cases i <;> simp at hv <;> omega
  · intro i j he
    have hv := congrArg Fin.val he
    change ![45,52,53] i=j.val at hv
    have hj := j.isLt
    fin_cases i <;> simp at hv <;> omega

theorem loopProtected_ge54 (b R : Nat) (j : Fin (registers b R+1)) (hj : 54≤j.val) :
    LoopProtected (layout b R) (loop b R) j := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro he; have hv := congrArg Fin.val he; change j.val=47 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change j.val=48 at hv; omega
  · intro i he
    have hv := congrArg Fin.val he
    change j.val=i.val at hv
    have hi := i.isLt
    omega
  · intro he; have hv := congrArg Fin.val he; change j.val=46 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change j.val=51 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change j.val=52 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change j.val=53 at hv; omega

theorem buffer_outside_saved (b R : Nat) (j : Fin (registers b R+1)) (hj : 54≤j.val ∧ j.val≤55) :
    ∀ i,j≠(layout b R).saved i := by
  intro i he
  have hv := congrArg Fin.val he
  cases i with
  | inl i => change j.val=coreAddress i at hv; have hb := coreAddress_bounds i; omega
  | inr i => change j.val=56+i.val at hv; omega
theorem buffer_outside_loop (b R : Nat) (j : Fin (registers b R+1)) (hj : 54≤j.val) :
    ∀ i,j≠loop b R i := by
  intro i he
  have hv := congrArg Fin.val he
  change j.val=![45,52,53] i at hv
  fin_cases i <;> simp at hv <;> omega

def editSource (b R r : Nat) (hr : r≤R) (i : Fin r) : TreeWordCorrection.EditSource (registers b R) :=
  (⟨56+b+i.val,by unfold registers width; have hi := i.isLt; omega⟩,
   ⟨56+b+R+i.val,by unfold registers width; have hi := i.isLt; omega⟩)
def editSources (b R r : Nat) (hr : r≤R) := (List.finRange r).map (editSource b R r hr)

theorem editSources_safe (b R r : Nat) (hr : r≤R) :
    LoopSources (layout b R) (loop b R) (editSources b R r hr) := by
  intro source hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact ⟨loopProtected_ge54 b R _ (by dsimp [editSource]; omega),
    loopProtected_ge54 b R _ (by dsimp [editSource]; omega)⟩
theorem editSources_buffers (b R r : Nat) (hr : r≤R) :
    ∀ source∈editSources b R r hr,
      (source.1≠localBuffer b R ∧ source.2≠localBuffer b R) ∧
      (source.1≠anchorBuffer b R ∧ source.2≠anchorBuffer b R) := by
  intro source hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  constructor <;> constructor <;> intro he <;> have hv := congrArg Fin.val he <;>
    simp only [editSource,localBuffer,anchorBuffer] at hv <;> omega

end QuartetApprox.TreeWordGlobal
