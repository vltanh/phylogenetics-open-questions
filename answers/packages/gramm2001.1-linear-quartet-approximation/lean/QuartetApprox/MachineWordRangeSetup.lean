module
public import QuartetApprox.MachineWordRange
@[expose] public section
namespace QuartetApprox.WordProgram
variable {K : Nat}

theorem extend_registers_self (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) : Function.extend slot (fun i => r (slot i)) r=r := by
  funext j
  by_cases hj : ∃ i,slot i=j
  · obtain ⟨i,rfl⟩ := hj
    exact hi.extend_apply _ _ i
  · exact Function.extend_apply' _ _ _ hj

def rangeSetup (slot : Fin 3 → Fin (K+1)) (index : Fin (K+1)) :=
  sequence (clearProgram (slot 1)) (sequence (clearProgram index)
    (sequence (clearProgram (slot 2)) (WordCopy.program.mapRegisters slot)))

def rangeSetupFrame (slot : Fin 3 → Fin (K+1)) (index : Fin (K+1)) (r : RegisterFile K) :=
  Function.update (Function.update (Function.update r (slot 1) []) index []) (slot 2) []

def rangeSetupRegisters (slot : Fin 3 → Fin (K+1)) (index : Fin (K+1))
    (n : Nat) (r : RegisterFile K) :=
  Function.update (rangeSetupFrame slot index r) (slot 1) (List.replicate n true)

/-- Reset a loop's private registers, then copy its saved unary bound to
the remaining-count register. Arbitrary prior private contents are allowed. -/
theorem rangeSetup_eval (slot : Fin 3 → Fin (K+1)) (hi : Function.Injective slot)
    (index : Fin (K+1)) (hi0 : index≠slot 0) (hi1 : index≠slot 1) (hi2 : index≠slot 2)
    (n : Nat) (r : RegisterFile K) (hn : r (slot 0)=List.replicate n true) :
    (rangeSetup slot index).eval
        ((r (slot 1)).length+(r index).length+(r (slot 2)).length+7*n+13)
        ⟨(rangeSetup slot index).start,r⟩=
      some ⟨.second (.second (.second .halt)),rangeSetupRegisters slot index n r⟩ := by
  let r1 := Function.update r (slot 1) []
  let r2 := Function.update r1 index []
  let r3 := Function.update r2 (slot 2) []
  have h01 : slot 0≠slot 1 := hi.ne (by decide)
  have h02 : slot 0≠slot 2 := hi.ne (by decide)
  have h12 : slot 1≠slot 2 := hi.ne (by decide)
  have hclear1 := eval_clearProgram (slot 1) r
  have hclearI : (clearProgram index).eval ((r index).length+2) ⟨false,r1⟩=some ⟨true,r2⟩ := by
    simpa only [r1,Function.update_of_ne hi1] using eval_clearProgram index r1
  have hclear2 : (clearProgram (slot 2)).eval ((r (slot 2)).length+2) ⟨false,r2⟩=some ⟨true,r3⟩ := by
    simpa only [r2,r1,Function.update_of_ne (Ne.symm hi2),Function.update_of_ne (Ne.symm h12)]
      using eval_clearProgram (slot 2) r2
  have hr30 : r3 (slot 0)=List.replicate n true := by
    simpa only [r3,r2,r1,Function.update_of_ne h02,Function.update_of_ne (Ne.symm hi0),
      Function.update_of_ne h01] using hn
  have hr31 : r3 (slot 1)=[] := by
    simp only [r3,r2,r1,Function.update_of_ne h12,Function.update_of_ne (Ne.symm hi1),Function.update_self]
  have hr32 : r3 (slot 2)=[] := Function.update_self _ _ _
  have hsmall : (![List.replicate n true,[],[]] : RegisterFile 2)=(fun i => r3 (slot i)) := by
    funext i
    fin_cases i
    · exact hr30.symm
    · exact hr31.symm
    · exact hr32.symm
  have hembed : Function.extend slot ![List.replicate n true,[],[]] r3=r3 := by
    rw [hsmall]
    exact extend_registers_self slot hi r3
  have hfinal : Function.extend slot ![List.replicate n true,List.replicate n true,[]] r3=
      Function.update r3 (slot 1) (List.replicate n true) := by
    rw [← update_vector3_1 (List.replicate n true) [] [] (List.replicate n true),
      ← update_extend_registers slot hi,hembed]
  have hcopy : (WordCopy.program.mapRegisters slot).eval (7*n+4)
      ⟨WordCopyState.read,r3⟩=some ⟨.halt,rangeSetupRegisters slot index n r⟩ := by
    simpa only [WordConfig.mapRegisters,hembed,hfinal,List.length_replicate,
      rangeSetupRegisters,rangeSetupFrame,r3,r2,r1]
      using WordCopy.eval_copy_frame slot hi r3 (List.replicate n true)
  have hlast := sequence_eval (clearProgram (slot 2)) (WordCopy.program.mapRegisters slot)
    ((r (slot 2)).length+2) _ _ (7*n+4) _ hclear2 hcopy
  have hmiddle := sequence_eval (clearProgram index)
    (sequence (clearProgram (slot 2)) (WordCopy.program.mapRegisters slot))
    ((r index).length+2) _ _ _ _ hclearI hlast
  have hfirst := sequence_eval (clearProgram (slot 1))
    (sequence (clearProgram index) (sequence (clearProgram (slot 2)) (WordCopy.program.mapRegisters slot)))
    ((r (slot 1)).length+2) _ _ _ _ hclear1 hmiddle
  convert hfirst using 1 <;> congr 1 <;> omega

@[simp] theorem rangeSetupRegisters_counter (slot : Fin 3 → Fin (K+1))
    (index : Fin (K+1)) (n : Nat) (r : RegisterFile K) :
    rangeSetupRegisters slot index n r (slot 1)=List.replicate n true := Function.update_self _ _ _

theorem rangeSetupRegisters_index (slot : Fin 3 → Fin (K+1)) (index : Fin (K+1))
    (hi1 : index≠slot 1) (hi2 : index≠slot 2) (n : Nat) (r : RegisterFile K) :
    rangeSetupRegisters slot index n r index=[] := by
  simp only [rangeSetupRegisters,rangeSetupFrame,Function.update_of_ne hi1,
    Function.update_of_ne hi2,Function.update_self]

end QuartetApprox.WordProgram
