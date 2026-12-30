module
public import QuartetApprox.MachineWordCopyInto
@[expose] public section
namespace QuartetApprox

theorem extend_registerFile_self {A B : Type} (slot : A → B) (hi : Function.Injective slot)
    (r : B → List Bool) : Function.extend slot (fun i => r (slot i)) r=r := by
  funext j
  by_cases hj : ∃ i,slot i=j
  · obtain ⟨i,rfl⟩ := hj
    exact hi.extend_apply _ _ i
  · exact Function.extend_apply' _ _ _ hj

namespace UnaryCompare
open WordProgram
variable {K : Nat}

def copyA (slot : Fin 5 → Fin (K+1)) : Fin 3 → Fin (K+1) := fun i => slot (![0,2,4] i)
def copyB (slot : Fin 5 → Fin (K+1)) : Fin 3 → Fin (K+1) := fun i => slot (![1,3,4] i)
def copied (slot : Fin 5 → Fin (K+1)) : Fin 2 → Fin (K+1) := fun i => slot (![2,3] i)

theorem copyA_injective (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (copyA slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem copyB_injective (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (copyB slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem copied_injective (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (copied slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Compare two saved unary words through actual copies. All registers
outside the three specified work slots are preserved. -/
def preserveProgram (slot : Fin 5 → Fin (K+1)) :=
  sequence (copyProgram (copyA slot))
    (sequence (copyProgram (copyB slot)) (program.mapRegisters (copied slot)))

def compareRegisters (slot : Fin 5 → Fin (K+1)) (a b : Nat) (r : RegisterFile K) :=
  Function.update (Function.update (Function.update r (slot 4) [])
    (slot 2) (List.replicate (a-b-1) true)) (slot 3) (List.replicate (b-a-1) true)

theorem preserveProgram_eval (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (a b : Nat) (r : RegisterFile K)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true) :
    (preserveProgram slot).eval
        ((r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+7*a+7*b+2*min a b+25)
        ⟨(preserveProgram slot).start,r⟩=
      some ⟨.second (.second (result a b)),compareRegisters slot a b r⟩ := by
  let rA := copyRegisters (copyA slot) r
  let rB := copyRegisters (copyB slot) rA
  have hA := copyProgram_eval (copyA slot) (copyA_injective slot hi) r
  have hA' : (copyProgram (copyA slot)).eval
      ((r (slot 2)).length+(r (slot 4)).length+7*a+10)
      ⟨(copyProgram (copyA slot)).start,r⟩=some ⟨.second (.second .halt),rA⟩ := by
    simpa [copyA,ha,rA] using hA
  have hA1 : rA (slot 1)=List.replicate b true := by
    simpa [rA,copyRegisters,copyA,Function.update,hi.eq_iff] using hb
  have hA2 : rA (slot 2)=List.replicate a true := by
    simp [rA,copyRegisters,copyA,ha]
  have hA3 : rA (slot 3)=r (slot 3) := by
    simp [rA,copyRegisters,copyA,Function.update,hi.eq_iff]
  have hA4 : rA (slot 4)=[] := by
    simp [rA,copyRegisters,copyA,Function.update,hi.eq_iff]
  have hB := copyProgram_eval (copyB slot) (copyB_injective slot hi) rA
  have hB' : (copyProgram (copyB slot)).eval ((r (slot 3)).length+7*b+10)
      ⟨(copyProgram (copyB slot)).start,rA⟩=some ⟨.second (.second .halt),rB⟩ := by
    simpa [copyB,hA1,hA3,hA4,rB] using hB
  have hB2 : rB (slot 2)=List.replicate a true := by
    simpa [rB,copyRegisters,copyB,Function.update,hi.eq_iff] using hA2
  have hB3 : rB (slot 3)=List.replicate b true := by
    simp [rB,copyRegisters,copyB,hA1]
  have hsmall : (![List.replicate a true,List.replicate b true] : RegisterFile 1)=
      (fun i => rB (copied slot i)) := by
    funext i
    fin_cases i
    · exact hB2.symm
    · exact hB3.symm
  have hembed : Function.extend (copied slot) ![List.replicate a true,List.replicate b true] rB=rB := by
    rw [hsmall]
    exact extend_registerFile_self (copied slot) (copied_injective slot hi) rB
  have hv : (![List.replicate (a-b-1) true,List.replicate (b-a-1) true] : RegisterFile 1)=
      Function.update (Function.update ![List.replicate a true,List.replicate b true]
        0 (List.replicate (a-b-1) true)) 1 (List.replicate (b-a-1) true) := by
    funext i
    fin_cases i <;> simp
  have hfinal : Function.extend (copied slot)
      ![List.replicate (a-b-1) true,List.replicate (b-a-1) true] rB=
      compareRegisters slot a b r := by
    rw [hv,← update_extend_registers (copied slot) (copied_injective slot hi),
      ← update_extend_registers (copied slot) (copied_injective slot hi),hembed]
    funext j
    by_cases hj2 : j=slot 2
    · subst j
      simp [compareRegisters,copied,Function.update,hi.eq_iff]
    · by_cases hj3 : j=slot 3
      · subst j
        simp [compareRegisters,copied,Function.update,hi.eq_iff]
      · by_cases hj4 : j=slot 4
        · subst j
          simp [compareRegisters,copied,rB,rA,copyRegisters,copyA,copyB,Function.update,hi.eq_iff]
        · simp [compareRegisters,copied,rB,rA,copyRegisters,copyA,copyB,Function.update,hj2,hj3,hj4]
  have hcompare := eval_mapRegisters program (copied slot) (copied_injective slot hi) rB
    (2*min a b+3) ⟨.left,![List.replicate a true,List.replicate b true]⟩
  rw [eval_compare] at hcompare
  have hcompare' : (program.mapRegisters (copied slot)).eval (2*min a b+3)
      ⟨.left,rB⟩=some ⟨result a b,compareRegisters slot a b r⟩ := by
    simpa only [WordConfig.mapRegisters,hembed,hfinal,Option.map_some] using hcompare
  have hlast := sequence_eval (copyProgram (copyB slot)) (program.mapRegisters (copied slot))
    _ _ _ _ _ hB' hcompare'
  have hfirst := sequence_eval (copyProgram (copyA slot))
    (sequence (copyProgram (copyB slot)) (program.mapRegisters (copied slot)))
    _ _ _ _ _ hA' hlast
  convert hfirst using 1 <;> congr 1 <;> omega

theorem compareRegisters_frame (slot : Fin 5 → Fin (K+1)) (a b : Nat) (r : RegisterFile K)
    (j : Fin (K+1)) (hj2 : j≠slot 2) (hj3 : j≠slot 3) (hj4 : j≠slot 4) :
    compareRegisters slot a b r j=r j := by
  simp only [compareRegisters,Function.update_of_ne hj2,Function.update_of_ne hj3,Function.update_of_ne hj4]

end UnaryCompare
end QuartetApprox
