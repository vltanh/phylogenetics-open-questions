module
public import QuartetApprox.TreeWordTagRead
public import QuartetApprox.TreeWordRouteFrame
public import QuartetApprox.TreeWordTripleData
public import QuartetApprox.MachineWordStreamLoop
@[expose] public section
namespace QuartetApprox.TreeWordRouteBody
open WordProgram
open TreeWordRelabel (unary)
open TreeWordTripleData (requestLabels wantedRequest)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def coordinateSlots : Fin 3 → Fin 32 := ![1,2,3]
def slots (value : Fin 3) : Fin 12 → Fin 32 :=
  ![coordinateSlots (requestLabels value 0),coordinateSlots (requestLabels value 1),
    coordinateSlots (requestLabels value 2),4,5,6,20,15,8,9,10,11]
theorem slots_injective (value : Fin 3) : Function.Injective (slots value) := by fin_cases value <;> decide
theorem slots_not_source (value : Fin 3) (i : Fin 12) : slots value i≠18 := by
  fin_cases value <;> fin_cases i <;> decide
theorem slots_not_acc (value : Fin 3) (i : Fin 12) (hi : i≠6) : slots value i≠20 :=
  (slots_injective value).ne hi

def route (value : Fin 3) := TreeWordRouteProgram.program.mapRegisters (slots value)
def program := branch (TreeWordTagRead.program (18 : Fin 32)) (fun q => route (TreeWordTagRead.decoded q))

noncomputable def registers (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) (tail : List Bool) (r : RegisterFile 31) :=
  TreeWordRouteProgram.framedRegisters (slots value) classes
    (values (requestLabels value 0)) (values (requestLabels value 1)) (values (requestLabels value 2))
    (cover _) (cover _) (cover _) (Function.update r 18 tail)

/-- The literal profile tag selects the original wanted triplet before
the actual finite router emits its local marked request. -/
theorem body_runs (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) (tail : List Bool)
    (r : RegisterFile 31) (S : Nat) (small : StreamSmall S (18 : Fin 32) 20 r)
    (array : r 15=encodeWords (TreeWordClassAt.words classes))
    (saved : ∀ i,r (coordinateSlots i)=unary (values i))
    (clean : ∀ j : Fin 32,j=4 ∨ j=5 ∨ j=6 → r j=[])
    (source : r 18=tagBits value++tail) :
    program.Runs (320*(S+1)) r
      (fun final => final=registers classes values cover value tail r) := by
  let r' := Function.update r (18 : Fin 32) tail
  have hsize (j : Fin 12) (hj : j≠6) : (r' (slots value j)).length ≤ S := by
    simpa only [r',Function.update_of_ne (slots_not_source value j)] using
      small (slots value j) (slots_not_source value j) (slots_not_acc value j hj)
  have hsaved (i : Fin 3) : r' (coordinateSlots i)=unary (values i) := by
    have hne : coordinateSlots i≠18 := by fin_cases i <;> decide
    simpa only [r',Function.update_of_ne hne] using saved i
  have hr := TreeWordRouteProgram.route_runs_saved (slots value) (slots_injective value) classes
    (values (requestLabels value 0)) (values (requestLabels value 1)) (values (requestLabels value 2))
    (cover _) (cover _) (cover _) r' S hsize
    (by simpa [r',slots,Function.update] using array)
    (by simpa [slots] using hsaved (requestLabels value 0))
    (by simpa [slots] using hsaved (requestLabels value 1))
    (by simpa [slots] using hsaved (requestLabels value 2))
    (by simpa [r',slots,Function.update] using clean 4 (by simp))
    (by simpa [r',slots,Function.update] using clean 5 (by simp))
    (by simpa [r',slots,Function.update] using clean 6 (by simp))
  have hread := TreeWordTagRead.eval_tag (18 : Fin 32) value tail r source
  have h := runs_branch (TreeWordTagRead.program (18 : Fin 32))
    (fun q => route (TreeWordTagRead.decoded q)) 3 (310*(S+1)) r ⟨.inr value,r'⟩ _ hread hr
  exact h.mono (by omega)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordRouteBody
