module
public import QuartetApprox.TreeWordRouteBody
public import QuartetApprox.TreeWordRouteBounds
@[expose] public section
namespace QuartetApprox.TreeWordRouteBody
open WordProgram
open TreeWordRelabel (unary)
open TreeWordTripleData (requestLabels wantedRequest)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def writes : Finset (Fin 32) := {4,5,6,8,9,10,11,18,20}

theorem local_small (value : Fin 3) (tail : List Bool) (r : RegisterFile 31) (S : Nat)
    (small : StreamSmall S (18 : Fin 32) 20 r) :
    ∀ i,i≠6 → ((Function.update r (18 : Fin 32) tail) (slots value i)).length ≤ S := by
  intro i hi
  simpa only [Function.update_of_ne (slots_not_source value i)] using
    small (slots value i) (slots_not_source value i) (slots_not_acc value i hi)

theorem source_exact (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) (tail : List Bool) (r : RegisterFile 31) :
    registers classes values cover value tail r 18=tail := by
  unfold registers
  rw [TreeWordRouteProgram.framed_outside]
  · exact Function.update_self _ _ _
  · rintro ⟨i,he⟩
    exact slots_not_source value i he

theorem frame (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) (tail : List Bool) (r : RegisterFile 31) :
    StreamFrame writes (registers classes values cover value tail r) r := by
  intro j hout
  have h18 : j≠18 := by intro he; subst j; exact hout (by decide)
  unfold registers
  by_cases inside : ∃ i,slots value i=j
  · obtain ⟨i,rfl⟩ := inside
    rw [TreeWordRouteProgram.framed_value (slots value) (slots_injective value)]
    have saved : i=0 ∨ i=1 ∨ i=2 ∨ i=7 := by
      fin_cases i <;> first | decide | exact False.elim (hout (by simp [writes,slots]))
    rw [TreeWordRouteProgram.saved_frame _ _ _ _ _ _ _ _ _ saved,
      Function.update_of_ne (slots_not_source value i)]
  · rw [TreeWordRouteProgram.framed_outside (slots value) classes _ _ _ (cover _) (cover _) (cover _)
      (Function.update r 18 tail) j inside,
      Function.update_of_ne h18]

theorem small_preserved (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) (tail : List Bool)
    (r : RegisterFile 31) (S : Nat) (small : StreamSmall S (18 : Fin 32) 20 r)
    (array : r 15=encodeWords (TreeWordClassAt.words classes)) :
    StreamSmall S (18 : Fin 32) 20 (registers classes values cover value tail r) := by
  intro j h18 h20
  unfold registers
  by_cases inside : ∃ i,slots value i=j
  · obtain ⟨i,rfl⟩ := inside
    have hi6 : i≠6 := by intro he; subst i; exact h20 rfl
    apply TreeWordRouteProgram.framed_bound_except (slots value) (slots_injective value)
      classes _ _ _ (cover _) (cover _) (cover _) (Function.update r 18 tail) S
      (local_small value tail r S small) _ i hi6
    simpa [slots,Function.update] using array
  · rw [TreeWordRouteProgram.framed_outside (slots value) classes _ _ _ (cover _) (cover _) (cover _)
      (Function.update r 18 tail) j inside,
      Function.update_of_ne h18]
    exact small j h18 h20

def emits (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) :=
  TreeWordRouteProgram.requestBits (TreeWordRouteStream.finiteRoute
    (classes[values (requestLabels value 0)]'(cover _)) (classes[values (requestLabels value 1)]'(cover _))
    (classes[values (requestLabels value 2)]'(cover _)) (wantedRequest values value))

theorem accumulator (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) (tail : List Bool)
    (r : RegisterFile 31) (saved : ∀ i,r (coordinateSlots i)=unary (values i)) :
    registers classes values cover value tail r 20=(emits classes values cover value).reverse++r 20 := by
  let r' := Function.update r (18 : Fin 32) tail
  have hsaved (i : Fin 3) : r' (coordinateSlots i)=unary (values i) := by
    have hi : coordinateSlots i≠18 := by fin_cases i <;> decide
    simpa only [r',Function.update_of_ne hi] using saved i
  have he := TreeWordRouteProgram.framed_accumulator (slots value) (slots_injective value) classes
    (values (requestLabels value 0)) (values (requestLabels value 1)) (values (requestLabels value 2))
    (cover _) (cover _) (cover _) r'
    (by simpa [slots] using hsaved (requestLabels value 0))
    (by simpa [slots] using hsaved (requestLabels value 1))
    (by simpa [slots] using hsaved (requestLabels value 2))
  simpa only [registers,emits,wantedRequest,slots,Matrix.cons_val,r',
    Function.update_of_ne (show (20 : Fin 32)≠18 by decide)] using he

theorem clean_preserved (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) (tail : List Bool) (r : RegisterFile 31)
    (clean : ∀ j : Fin 32,j=4 ∨ j=5 ∨ j=6 → r j=[]) :
    registers classes values cover value tail r 4=[] ∧
    registers classes values cover value tail r 5=[] ∧
    registers classes values cover value tail r 6=[] := by
  let r' := Function.update r (18 : Fin 32) tail
  have hc := TreeWordRouteProgram.scratch_clean classes
    (values (requestLabels value 0)) (values (requestLabels value 1)) (values (requestLabels value 2))
    (cover _) (cover _) (cover _) (fun i => r' (slots value i))
    (by simpa [r',slots,Function.update] using clean 4 (by simp))
    (by simpa [r',slots,Function.update] using clean 5 (by simp))
    (by simpa [r',slots,Function.update] using clean 6 (by simp))
  unfold registers
  change TreeWordRouteProgram.framedRegisters _ _ _ _ _ _ _ _ _ ((slots value) 3)=[] ∧
    TreeWordRouteProgram.framedRegisters _ _ _ _ _ _ _ _ _ ((slots value) 4)=[] ∧
    TreeWordRouteProgram.framedRegisters _ _ _ _ _ _ _ _ _ ((slots value) 5)=[]
  simpa only [TreeWordRouteProgram.framed_value (slots value) (slots_injective value),r'] using hc

end QuartetApprox.TreeWordRouteBody
