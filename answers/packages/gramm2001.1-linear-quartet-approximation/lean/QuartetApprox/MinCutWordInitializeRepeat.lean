module
public import QuartetApprox.MinCutWordAugmentMatrix
public import QuartetApprox.MachineWordWrite
@[expose] public section
namespace QuartetApprox.MinCut.Word.InitializeRepeat
open WordProgram

def wordSlots : Fin 3 → Fin 7 := ![0,3,4]
def counterSlots : Fin 3 → Fin 7 := ![1,5,6]
def writeSlots : Fin 2 → Fin 7 := ![3,2]
theorem wordSlots_injective : Function.Injective wordSlots := by decide
theorem counterSlots_injective : Function.Injective counterSlots := by decide
theorem writeSlots_injective : Function.Injective writeSlots := by decide
def body := sequence (copyProgram wordSlots) (WordWrite.program.mapRegisters writeSlots)
def loop := boundedLoop body (5 : Fin 7)
def program := sequence (clearProgram (2 : Fin 7)) (sequence (copyProgram counterSlots) loop)

theorem repeated_length (n : Nat) (word : List Bool) :
    (encodeWords (List.replicate n word)).length=n*(2*word.length+1) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,encodeWords_cons,List.length_append,encodeWord_length,ih]; ring

theorem body_eval (word acc : List Bool) (r : RegisterFile 6) (source : r 0=word.reverse) (dest : r 2=acc) :
    body.eval ((r 3).length+(r 4).length+7*word.length+10+(3*word.length+3)+1)
      ⟨body.start,r⟩=some ⟨.second .halt,
        Function.update (Function.update (copyRegisters wordSlots r) 3 []) 2 (encodeWord word++acc)⟩ := by
  let copied := copyRegisters wordSlots r
  have hc := copyProgram_eval wordSlots wordSlots_injective r
  have hc3 : copied 3=word.reverse := (copyRegisters_target wordSlots r).trans source
  have hc2 : copied 2=acc := (copyRegisters_frame wordSlots r 2 (by decide) (by decide)).trans dest
  have hs : (![word.reverse,acc] : RegisterFile 1)=(fun i => copied (writeSlots i)) := by
    funext i
    fin_cases i
    · exact hc3.symm
    · exact hc2.symm
  have embedded : Function.extend writeSlots ![word.reverse,acc] copied=copied := by
    rw [hs]
    exact extend_registerFile_self writeSlots writeSlots_injective copied
  have output : Function.extend writeSlots ![[],encodeWord word++acc] copied=
      Function.update (Function.update copied 3 []) 2 (encodeWord word++acc) := by
    have hv : (![[],encodeWord word++acc] : RegisterFile 1)=
        Function.update (Function.update ![word.reverse,acc] 0 []) 1 (encodeWord word++acc) := by
      funext i; fin_cases i <;> simp
    rw [hv,← update_extend_registers writeSlots writeSlots_injective,
      ← update_extend_registers writeSlots writeSlots_injective,embedded]
    rfl
  have hw := eval_mapRegisters WordWrite.program writeSlots writeSlots_injective copied (3*word.length+3)
    ⟨.delimiter,![word.reverse,acc]⟩
  rw [WordWrite.eval_write,Option.map_some] at hw
  have hw' : (WordWrite.program.mapRegisters writeSlots).eval (3*word.length+3) ⟨.delimiter,copied⟩=
      some ⟨.halt,Function.update (Function.update copied 3 []) 2 (encodeWord word++acc)⟩ := by
    simpa only [WordConfig.mapRegisters,embedded,output] using hw
  have hall := sequence_eval (copyProgram wordSlots) (WordWrite.program.mapRegisters writeSlots) _ _ _ _ _ hc hw'
  simpa only [body,WordProgram.sequence,WordConfig.mapState,wordSlots,Matrix.cons_val,source,List.length_reverse,copied] using hall

def Invariant (n S : Nat) (word : List Bool) (remaining : Nat) (r : RegisterFile 6) : Prop :=
  r 0=word.reverse ∧ r 1=List.replicate n true ∧ WordBound S r ∧
    ∃ processed,processed+remaining=n ∧ r 2=encodeWords (List.replicate processed word)

theorem loop_eval (n S : Nat) (word : List Bool) (wordSize : word.length≤S)
    (arraySize : (encodeWords (List.replicate n word)).length≤S)
    (r : RegisterFile 6) (invariant : Invariant n S word n r) (counter : r 5=List.replicate n true) :
    ∃ final : RegisterFile 6,Invariant n S word 0 final ∧ final 5=[] ∧
      loop.eval (n*(20*(S+1)+2)+2) ⟨.check,r⟩=some ⟨.halt,final⟩ := by
  apply repeat_eval body 5 (20*(S+1)) (Invariant n S word) _ n r invariant counter
  intro remaining r hI hcounter
  obtain ⟨processed,hcount,hacc⟩ := hI.2.2.2
  let popped := Function.update r (5 : Fin 7) (List.replicate remaining true)
  have pop0 : popped 0=word.reverse := by simpa [popped] using hI.1
  have pop2 : popped 2=encodeWords (List.replicate processed word) := by simpa [popped] using hacc
  have he := body_eval word (encodeWords (List.replicate processed word)) popped pop0 pop2
  let out := Function.update (Function.update (copyRegisters wordSlots popped) 3 []) 2
    (encodeWord word++encodeWords (List.replicate processed word))
  have size : (encodeWord word++encodeWords (List.replicate processed word)).length≤S := by
    have hp : processed+1≤n := by omega
    have hl := Nat.mul_le_mul_right (2*word.length+1) hp
    rw [← repeated_length (processed+1) word,← repeated_length n word] at hl
    simpa only [List.replicate_succ,encodeWords_cons] using hl.trans arraySize
  have poppedBound : WordBound S popped := WordBound.update S r hI.2.2.1 5 _ (by
    have h := hI.2.2.1 5
    simp only [hcounter,List.length_replicate] at h
    simp only [List.length_replicate]
    omega)
  have outBound : WordBound S out :=
    ((AugmentMatrix.copy_bound wordSlots popped S poppedBound).update _ _ _ [] (by simp)).update _ _ _ _ size
  have budget : (popped 3).length+(popped 4).length+7*word.length+10+(3*word.length+3)+1≤20*(S+1) := by
    have h3 := poppedBound 3
    have h4 := poppedBound 4
    omega
  have padded := body.eval_add_fuel _ (20*(S+1)-((popped 3).length+(popped 4).length+7*word.length+10+(3*word.length+3)+1)) _ _ he
  refine ⟨⟨.second .halt,out⟩,?_,?_,?_,?_,outBound,processed+1,by omega,?_⟩
  · simpa only [Nat.add_sub_of_le budget] using padded
  · simp [out,copyRegisters,wordSlots,popped,Function.update]
  · simp [out,copyRegisters,wordSlots,popped,Function.update,hI.1]
  · simp [out,copyRegisters,wordSlots,popped,Function.update,hI.2.1]
  · simp only [out,Function.update_self,List.replicate_succ,encodeWords_cons]

end QuartetApprox.MinCut.Word.InitializeRepeat
