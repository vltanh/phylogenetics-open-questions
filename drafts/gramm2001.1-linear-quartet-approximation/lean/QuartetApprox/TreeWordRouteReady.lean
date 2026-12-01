module
public import QuartetApprox.TreeWordRouteData
@[expose] public section
namespace QuartetApprox.TreeWordRouteReady
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

def clearTail := sequence (clearProgram (5 : Fin 32)) (clearProgram (6 : Fin 32))
def clear := sequence (clearProgram (4 : Fin 32)) clearTail
def program := sequence clear TreeWordRouteBody.program
def cleared (r : RegisterFile 31) := Function.update (Function.update (Function.update r 4 []) 5 []) 6 []
def clearClock (r : RegisterFile 31) := (r 4).length+(r 5).length+(r 6).length+8

theorem clear_eval (r : RegisterFile 31) :
    clear.eval (clearClock r) ⟨clear.start,r⟩=some ⟨.second (.second true),cleared r⟩ := by
  let r0 := Function.update r (4 : Fin 32) []
  let r1 := Function.update r0 (5 : Fin 32) []
  have h4 := eval_clearProgram (4 : Fin 32) r
  have h5 : (clearProgram (5 : Fin 32)).eval ((r 5).length+2) ⟨false,r0⟩=some ⟨true,r1⟩ := by
    simpa [r0,r1,Function.update] using eval_clearProgram (5 : Fin 32) r0
  have h6 : (clearProgram (6 : Fin 32)).eval ((r 6).length+2) ⟨false,r1⟩=some ⟨true,cleared r⟩ := by
    simpa [r0,r1,cleared,Function.update] using eval_clearProgram (6 : Fin 32) r1
  have ht := sequence_eval (clearProgram (5 : Fin 32)) (clearProgram (6 : Fin 32)) _ _ _ _ _ h5 h6
  have h := sequence_eval (clearProgram (4 : Fin 32)) clearTail _ _ _ _ _ h4 ht
  have hc : (r 4).length+2+((r 5).length+2+((r 6).length+2)+1)+1=clearClock r := by
    dsimp only [clearClock]; omega
  rw [hc] at h
  rw [show clear.start=.first false from rfl]
  simpa only [clear,WordConfig.mapState] using h

theorem cleared_small (r : RegisterFile 31) (S : Nat) (h : StreamSmall S (18 : Fin 32) 20 r) :
    StreamSmall S (18 : Fin 32) 20 (cleared r) :=
  StreamSmall.update _ _ _ _ (StreamSmall.update _ _ _ _ (StreamSmall.update _ _ _ _ h 4 [] (by simp)) 5 [] (by simp))
    6 [] (by simp)

theorem cleared_frame (r : RegisterFile 31) : StreamFrame TreeWordRouteBody.writes (cleared r) r := by
  intro j hj
  have h4 : j≠4 := by intro h; subst j; exact hj (by decide)
  have h5 : j≠5 := by intro h; subst j; exact hj (by decide)
  have h6 : j≠6 := by intro h; subst j; exact hj (by decide)
  simp only [cleared,Function.update_of_ne h4,Function.update_of_ne h5,Function.update_of_ne h6]

theorem runs (classes : List (Fin 3)) (values : Fin 3 → Nat)
    (cover : ∀ i,values i<classes.length) (value : Fin 3) (tail : List Bool)
    (r : RegisterFile 31) (S : Nat) (small : StreamSmall S (18 : Fin 32) 20 r)
    (array : r 15=encodeWords (TreeWordClassAt.words classes))
    (saved : ∀ i,r (TreeWordRouteBody.coordinateSlots i)=unary (values i))
    (source : r 18=tagBits value++tail) :
    program.Runs (330*(S+1)) r (fun final =>
      StreamFrame TreeWordRouteBody.writes final r ∧ StreamSmall S (18 : Fin 32) 20 final ∧
      final 18=tail ∧ final 20=(TreeWordRouteBody.emits classes values cover value).reverse++r 20) := by
  have hsmall := cleared_small r S small
  have harray : cleared r 15=encodeWords (TreeWordClassAt.words classes) := by
    simpa [cleared,Function.update] using array
  have hsaved (i : Fin 3) : cleared r (TreeWordRouteBody.coordinateSlots i)=unary (values i) := by
    have h := saved i
    fin_cases i <;> simpa [cleared,TreeWordRouteBody.coordinateSlots,Function.update] using h
  have hclean (j : Fin 32) (hj : j=4 ∨ j=5 ∨ j=6) : cleared r j=[] := by
    rcases hj with rfl | rfl | rfl <;> simp [cleared,Function.update]
  have hsource : cleared r 18=tagBits value++tail := by simpa [cleared,Function.update] using source
  obtain ⟨final,he,hpost⟩ := TreeWordRouteBody.body_runs classes values cover value tail
    (cleared r) S hsmall harray hsaved hclean hsource
  have h := sequence_eval clear TreeWordRouteBody.program (clearClock r)
    ⟨clear.start,r⟩ ⟨.second (.second true),cleared r⟩ (320*(S+1)) final (clear_eval r) he
  have hrun : program.Runs (clearClock r+320*(S+1)+1) r
      (fun out => out=TreeWordRouteBody.registers classes values cover value tail (cleared r)) :=
    ⟨final.mapState .second,h,hpost⟩
  have bound : clearClock r+320*(S+1)+1 ≤ 330*(S+1) := by
    have h4 := small 4 (by decide) (by decide)
    have h5 := small 5 (by decide) (by decide)
    have h6 := small 6 (by decide) (by decide)
    dsimp only [clearClock]
    omega
  exact (hrun.mono bound).post (by
    intro out hout
    subst out
    refine ⟨?_,TreeWordRouteBody.small_preserved classes values cover value tail (cleared r) S hsmall harray,
      TreeWordRouteBody.source_exact classes values cover value tail (cleared r),?_⟩
    · intro j hj
      exact (TreeWordRouteBody.frame classes values cover value tail (cleared r) j hj).trans
        (cleared_frame r j hj)
    · simpa [cleared,Function.update] using TreeWordRouteBody.accumulator classes values cover value tail (cleared r) hsaved)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.TreeWordRouteReady
