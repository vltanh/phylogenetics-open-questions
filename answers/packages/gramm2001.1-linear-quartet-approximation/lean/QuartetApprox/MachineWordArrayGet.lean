module
public import QuartetApprox.MachineWordArrayWrite
@[expose] public section
namespace QuartetApprox.WordArrayGet
open WordProgram
variable {K : Nat}

def arraySlots (slot : Fin 6 → Fin (K+1)) : Fin 3 → Fin (K+1) := fun i => slot (![0,2,5] i)
def indexSlots (slot : Fin 6 → Fin (K+1)) : Fin 3 → Fin (K+1) := fun i => slot (![1,3,5] i)
def readSlots (slot : Fin 6 → Fin (K+1)) : Fin 3 → Fin (K+1) := fun i => slot (![2,3,4] i)

theorem arraySlots_injective (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (arraySlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
theorem indexSlots_injective (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (indexSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
theorem readSlots_injective (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot) :
    Function.Injective (readSlots slot) := by
  apply hi.comp
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Read-only array lookup is composed solely from the verified concrete
clear/copy/indexed-scan programs. Slots0,1 are saved array/index;2,3,4,5
are array work, index work, output and copy temporary. -/
def program (slot : Fin 6 → Fin (K+1)) := sequence (clearProgram (slot 4))
  (sequence (copyProgram (arraySlots slot))
    (sequence (copyProgram (indexSlots slot)) (WordArrayRead.program.mapRegisters (readSlots slot))))

def frame (slot : Fin 6 → Fin (K+1)) (r : RegisterFile K) :=
  copyRegisters (indexSlots slot) (copyRegisters (arraySlots slot) (Function.update r (slot 4) []))

noncomputable def outputRegisters (slot : Fin 6 → Fin (K+1)) (after : List (List Bool))
    (word : List Bool) (r : RegisterFile K) :=
  Function.extend (readSlots slot) ![encodeWords after,[],word.reverse] (frame slot r)

def lookupClock (slot : Fin 6 → Fin (K+1)) (before after : List (List Bool))
    (word : List Bool) (r : RegisterFile K) :=
  (r (slot 4)).length+(r (slot 2)).length+(r (slot 5)).length+(r (slot 3)).length+
    7*(encodeWords (before++word::after)).length+7*before.length+
      ((encodeWords before).length+before.length+3*word.length+3)+25

theorem eval_get (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (word : List Bool) (r : RegisterFile K)
    (ha : r (slot 0)=encodeWords (before++word::after))
    (hindex : r (slot 1)=List.replicate before.length true) :
    (program slot).eval (lookupClock slot before after word r) ⟨(program slot).start,r⟩=
      some ⟨.second (.second (.second .halt)),outputRegisters slot after word r⟩ := by
  let r0 := Function.update r (slot 4) []
  let rA := copyRegisters (arraySlots slot) r0
  let rB := copyRegisters (indexSlots slot) rA
  have hclear := eval_clearProgram (slot 4) r
  have hr00 : r0 (slot 0)=encodeWords (before++word::after) := by
    simpa [r0,Function.update,hi.eq_iff] using ha
  have hr02 : r0 (slot 2)=r (slot 2) := by simp [r0,Function.update,hi.eq_iff]
  have hr05 : r0 (slot 5)=r (slot 5) := by simp [r0,Function.update,hi.eq_iff]
  have hA := copyProgram_eval (arraySlots slot) (arraySlots_injective slot hi) r0
  have hA' : (copyProgram (arraySlots slot)).eval
      ((r (slot 2)).length+(r (slot 5)).length+7*(encodeWords (before++word::after)).length+10)
      ⟨(copyProgram (arraySlots slot)).start,r0⟩=some ⟨.second (.second .halt),rA⟩ := by
    simpa [arraySlots,hr00,hr02,hr05,rA] using hA
  have hA1 : rA (slot 1)=List.replicate before.length true := by
    simpa [rA,r0,copyRegisters,arraySlots,Function.update,hi.eq_iff] using hindex
  have hA3 : rA (slot 3)=r (slot 3) := by
    simp [rA,r0,copyRegisters,arraySlots,Function.update,hi.eq_iff]
  have hA5 : rA (slot 5)=[] := by
    simp [rA,r0,copyRegisters,arraySlots,Function.update,hi.eq_iff]
  have hB := copyProgram_eval (indexSlots slot) (indexSlots_injective slot hi) rA
  have hB' : (copyProgram (indexSlots slot)).eval ((r (slot 3)).length+7*before.length+10)
      ⟨(copyProgram (indexSlots slot)).start,rA⟩=some ⟨.second (.second .halt),rB⟩ := by
    simpa [indexSlots,hA1,hA3,hA5,rB] using hB
  have hB2 : rB (slot 2)=encodeWords (before++word::after) := by
    simpa [rB,rA,r0,copyRegisters,arraySlots,indexSlots,Function.update,hi.eq_iff] using ha
  have hB3 : rB (slot 3)=List.replicate before.length true := by
    simp [rB,copyRegisters,indexSlots,hA1]
  have hB4 : rB (slot 4)=[] := by
    simp [rB,rA,r0,copyRegisters,arraySlots,indexSlots,Function.update,hi.eq_iff]
  have hsmall : (![encodeWords (before++word::after),List.replicate before.length true,[]] : RegisterFile 2)=
      (fun i => rB (readSlots slot i)) := by
    funext i
    fin_cases i
    · exact hB2.symm
    · exact hB3.symm
    · exact hB4.symm
  have hembed : Function.extend (readSlots slot)
      ![encodeWords (before++word::after),List.replicate before.length true,[]] rB=rB := by
    rw [hsmall]
    exact extend_registerFile_self (readSlots slot) (readSlots_injective slot hi) rB
  have hread := eval_mapRegisters WordArrayRead.program (readSlots slot) (readSlots_injective slot hi) rB
    ((encodeWords before).length+before.length+3*word.length+3)
    ⟨.check,![encodeWords (before++word::after),List.replicate before.length true,[]]⟩
  rw [WordArrayRead.eval_read] at hread
  have hread' : (WordArrayRead.program.mapRegisters (readSlots slot)).eval
      ((encodeWords before).length+before.length+3*word.length+3) ⟨.check,rB⟩=
      some ⟨.halt,outputRegisters slot after word r⟩ := by
    simpa only [WordConfig.mapRegisters,hembed,Option.map_some,List.append_nil,outputRegisters,frame,rB,rA,r0]
      using hread
  have hlast := sequence_eval (copyProgram (indexSlots slot))
    (WordArrayRead.program.mapRegisters (readSlots slot)) _ _ _ _ _ hB' hread'
  have hmiddle := sequence_eval (copyProgram (arraySlots slot))
    (sequence (copyProgram (indexSlots slot)) (WordArrayRead.program.mapRegisters (readSlots slot)))
    _ _ _ _ _ hA' hlast
  have hfirst := sequence_eval (clearProgram (slot 4))
    (sequence (copyProgram (arraySlots slot))
      (sequence (copyProgram (indexSlots slot)) (WordArrayRead.program.mapRegisters (readSlots slot))))
    _ _ _ _ _ hclear hmiddle
  convert hfirst using 1 <;> congr 1 <;> dsimp only [lookupClock] <;> omega

theorem output_value (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (word : List Bool) (r : RegisterFile K) :
    outputRegisters slot after word r (slot 4)=word.reverse :=
  (readSlots_injective slot hi).extend_apply _ _ 2

theorem output_frame (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (after : List (List Bool)) (word : List Bool) (r : RegisterFile K)
    (j : Fin (K+1)) (h2 : j≠slot 2) (h3 : j≠slot 3) (h4 : j≠slot 4) (h5 : j≠slot 5) :
    outputRegisters slot after word r j=r j := by
  have hj : ¬∃ i,readSlots slot i=j := by
    rintro ⟨i,he⟩
    fin_cases i <;> simp [readSlots] at he <;> first | exact h2 he.symm | exact h3 he.symm | exact h4 he.symm
  rw [outputRegisters,Function.extend_apply' _ _ _ hj]
  simp [frame,copyRegisters,arraySlots,indexSlots,Function.update,h2,h3,h4,h5]

theorem lookupClock_linear (slot : Fin 6 → Fin (K+1)) (before after : List (List Bool))
    (word : List Bool) (r : RegisterFile K) (S : Nat) (hsize : ∀ i,(r i).length ≤ S)
    (ha : r (slot 0)=encodeWords (before++word::after)) :
    lookupClock slot before after word r ≤ 30*(S+1) := by
  have harray : (encodeWords (before++word::after)).length ≤ S := by rw [← ha]; exact hsize _
  have hbefore := encodeWords_length_ge before
  have hs2 := hsize (slot 2)
  have hs3 := hsize (slot 3)
  have hs4 := hsize (slot 4)
  have hs5 := hsize (slot 5)
  simp only [encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length] at harray
  simp only [lookupClock,encodeWords_append,encodeWords_cons,List.length_append,encodeWord_length]
  omega

theorem eval_get_linear (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (word : List Bool) (r : RegisterFile K) (S : Nat)
    (hsize : ∀ i,(r i).length ≤ S) (ha : r (slot 0)=encodeWords (before++word::after))
    (hindex : r (slot 1)=List.replicate before.length true) :
    (program slot).eval (30*(S+1)) ⟨(program slot).start,r⟩=
      some ⟨.second (.second (.second .halt)),outputRegisters slot after word r⟩ := by
  have he := eval_get slot hi before after word r ha hindex
  have hb := lookupClock_linear slot before after word r S hsize ha
  have hp := (program slot).eval_add_fuel _ (30*(S+1)-lookupClock slot before after word r) _ _ he
  simpa only [Nat.add_sub_of_le hb] using hp

end QuartetApprox.WordArrayGet
