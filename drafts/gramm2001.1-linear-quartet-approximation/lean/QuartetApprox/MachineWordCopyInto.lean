module
public import QuartetApprox.MachineWordRangeSetup
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat}

/-- A reusable copy first clears arbitrary previous destination/work
contents. Its source and every other caller register are preserved. -/
def copyProgram (slot : Fin 3 → Fin (K+1)) :=
  sequence (clearProgram (slot 1))
    (sequence (clearProgram (slot 2)) (WordCopy.program.mapRegisters slot))

def copyRegisters (slot : Fin 3 → Fin (K+1)) (r : RegisterFile K) :=
  Function.update (Function.update r (slot 2) []) (slot 1) (r (slot 0))

theorem copyProgram_eval (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) :
    (copyProgram slot).eval ((r (slot 1)).length+(r (slot 2)).length+7*(r (slot 0)).length+10)
        ⟨(copyProgram slot).start,r⟩=
      some ⟨.second (.second .halt),copyRegisters slot r⟩ := by
  let r1 := Function.update r (slot 1) []
  let r2 := Function.update r1 (slot 2) []
  have h01 : slot 0≠slot 1 := hi.ne (by decide)
  have h02 : slot 0≠slot 2 := hi.ne (by decide)
  have h12 : slot 1≠slot 2 := hi.ne (by decide)
  have hclear1 := eval_clearProgram (slot 1) r
  have hclear2 : (clearProgram (slot 2)).eval ((r (slot 2)).length+2) ⟨false,r1⟩=some ⟨true,r2⟩ := by
    simpa only [r1,Function.update_of_ne (Ne.symm h12)] using eval_clearProgram (slot 2) r1
  have hr20 : r2 (slot 0)=r (slot 0) := by
    simp only [r2,r1,Function.update_of_ne h02,Function.update_of_ne h01]
  have hr21 : r2 (slot 1)=[] := by
    simp only [r2,r1,Function.update_of_ne h12,Function.update_self]
  have hr22 : r2 (slot 2)=[] := Function.update_self _ _ _
  have hsmall : (![r (slot 0),[],[]] : RegisterFile 2)=(fun i => r2 (slot i)) := by
    funext i
    fin_cases i
    · exact hr20.symm
    · exact hr21.symm
    · exact hr22.symm
  have hembed : Function.extend slot ![r (slot 0),[],[]] r2=r2 := by
    rw [hsmall]
    exact extend_registers_self slot hi r2
  have hfinal : Function.extend slot ![r (slot 0),r (slot 0),[]] r2=
      Function.update r2 (slot 1) (r (slot 0)) := by
    rw [← update_vector3_1 (r (slot 0)) [] [] (r (slot 0)),
      ← update_extend_registers slot hi,hembed]
  have hregs : Function.update r2 (slot 1) (r (slot 0))=copyRegisters slot r := by
    funext j
    by_cases hj : j=slot 1
    · subst j
      simp [copyRegisters]
    · by_cases hj2 : j=slot 2
      · subst j
        simp [copyRegisters,r2,r1,h12,Ne.symm h12]
      · simp [copyRegisters,r2,r1,Function.update_of_ne hj,Function.update_of_ne hj2]
  have hcopy : (WordCopy.program.mapRegisters slot).eval (7*(r (slot 0)).length+4)
      ⟨WordCopyState.read,r2⟩=some ⟨.halt,copyRegisters slot r⟩ := by
    simpa only [WordConfig.mapRegisters,hembed,hfinal,hregs]
      using WordCopy.eval_copy_frame slot hi r2 (r (slot 0))
  have hlast := sequence_eval (clearProgram (slot 2)) (WordCopy.program.mapRegisters slot)
    ((r (slot 2)).length+2) _ _ _ _ hclear2 hcopy
  have hfirst := sequence_eval (clearProgram (slot 1))
    (sequence (clearProgram (slot 2)) (WordCopy.program.mapRegisters slot))
    ((r (slot 1)).length+2) _ _ _ _ hclear1 hlast
  convert hfirst using 1 <;> congr 1 <;> omega

@[simp] theorem copyRegisters_source (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) : copyRegisters slot r (slot 0)=r (slot 0) := by
  simp only [copyRegisters,Function.update_of_ne (hi.ne (show (0 : Fin 3)≠1 by decide)),
    Function.update_of_ne (hi.ne (show (0 : Fin 3)≠2 by decide))]

@[simp] theorem copyRegisters_target (slot : Fin 3 → Fin (K+1)) (r : RegisterFile K) :
    copyRegisters slot r (slot 1)=r (slot 0) := Function.update_self _ _ _

@[simp] theorem copyRegisters_work (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) : copyRegisters slot r (slot 2)=[] := by
  simp only [copyRegisters,Function.update_of_ne (hi.ne (show (2 : Fin 3)≠1 by decide)),Function.update_self]

theorem copyRegisters_frame (slot : Fin 3 → Fin (K+1)) (r : RegisterFile K) (j : Fin (K+1))
    (hj1 : j≠slot 1) (hj2 : j≠slot 2) : copyRegisters slot r j=r j := by
  simp only [copyRegisters,Function.update_of_ne hj1,Function.update_of_ne hj2]

end QuartetApprox.WordProgram
