module
public import QuartetApprox.TreeWordLocalInput
public import QuartetApprox.MachineWordWrite
public import QuartetApprox.MachineWordSimple
public import QuartetApprox.MachineWordCopyInto
@[expose] public section
namespace QuartetApprox.TreeWordEncodeSaved
open WordProgram
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

/-- A literal destructive reverse move, framed in any caller registers. -/
theorem move_saved {K : Nat} (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (word acc : List Bool) (r : RegisterFile K) (h0 : r (slot 0)=word) (h1 : r (slot 1)=acc) :
    (WordMove.program.mapRegisters slot).eval (2*word.length+2) ⟨.read,r⟩=
      some ⟨.halt,Function.update (Function.update r (slot 0) []) (slot 1) (word.reverse++acc)⟩ := by
  have hsmall : (![word,acc] : RegisterFile 1)=(fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  have hembed : Function.extend slot ![word,acc] r=r := by
    rw [hsmall]
    exact extend_registerFile_self slot hi r
  have hregs : (![[],word.reverse++acc] : RegisterFile 1)=
      Function.update (Function.update ![word,acc] 0 []) 1 (word.reverse++acc) := by
    funext i
    fin_cases i <;> simp
  have hfinal : Function.extend slot ![[],word.reverse++acc] r=
      Function.update (Function.update r (slot 0) []) (slot 1) (word.reverse++acc) := by
    rw [hregs,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
  have h := eval_mapRegisters WordMove.program slot hi r (2*word.length+2) ⟨.read,![word,acc]⟩
  rw [WordMove.eval_move] at h
  simpa only [WordConfig.mapRegisters,hembed,hfinal,Option.map_some] using h

/-- Prepend a literal encoded word from a saved reversed source. -/
theorem write_saved {K : Nat} (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (word : List Bool) (r : RegisterFile K) (h0 : r (slot 0)=word.reverse) :
    (WordWrite.program.mapRegisters slot).eval (3*word.length+3) ⟨.delimiter,r⟩=
      some ⟨.halt,Function.update (Function.update r (slot 0) []) (slot 1) (encodeWord word++r (slot 1))⟩ := by
  have hsmall : (![word.reverse,r (slot 1)] : RegisterFile 1)=(fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact h0.symm
    · rfl
  have hembed : Function.extend slot ![word.reverse,r (slot 1)] r=r := by
    rw [hsmall]
    exact extend_registerFile_self slot hi r
  have hregs : (![[],encodeWord word++r (slot 1)] : RegisterFile 1)=
      Function.update (Function.update ![word.reverse,r (slot 1)] 0 []) 1 (encodeWord word++r (slot 1)) := by
    funext i
    fin_cases i <;> simp
  have hfinal : Function.extend slot ![[],encodeWord word++r (slot 1)] r=
      Function.update (Function.update r (slot 0) []) (slot 1) (encodeWord word++r (slot 1)) := by
    rw [hregs,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
  have h := eval_mapRegisters WordWrite.program slot hi r (3*word.length+3) ⟨.delimiter,![word.reverse,r (slot 1)]⟩
  rw [WordWrite.eval_write] at h
  simpa only [WordConfig.mapRegisters,hembed,hfinal,Option.map_some] using h

def copySlots : Fin 3 → Fin 4 := ![0,2,3]
def moveSlots : Fin 2 → Fin 4 := ![2,3]
def writeSlots : Fin 2 → Fin 4 := ![3,1]
theorem slots_injective : Function.Injective copySlots ∧ Function.Injective moveSlots ∧ Function.Injective writeSlots := by decide

def copy := copyProgram copySlots
def move := WordMove.program.mapRegisters moveSlots
def write := WordWrite.program.mapRegisters writeSlots
def afterCopy := sequence move write
def program := sequence copy afterCopy

def resultRegisters (r : RegisterFile 3) : RegisterFile 3 :=
  Function.update (Function.update (Function.update r 2 []) 3 []) 1 (encodeWord (r 0)++r 1)
def clock (r : RegisterFile 3) : Nat := (r 2).length+(r 3).length+12*(r 0).length+17

/-- Construct the agreed self-delimiting encoding using only genuine
copy/reverse/write instructions, preserving the saved source and frame. -/
theorem eval_encode (r : RegisterFile 3) :
    program.eval (clock r) ⟨program.start,r⟩=some ⟨.second (.second .halt),resultRegisters r⟩ := by
  let r1 := copyRegisters copySlots r
  let r2 := Function.update (Function.update r1 (moveSlots 0) []) (moveSlots 1) ((r 0).reverse++[])
  have hcopy := copyProgram_eval copySlots slots_injective.1 r
  have hmove := move_saved moveSlots slots_injective.2.1 (r 0) [] r1
    (by simp [r1,copyRegisters,copySlots,moveSlots,Function.update])
    (by simp [r1,copyRegisters,copySlots,moveSlots,Function.update])
  have hwrite := write_saved writeSlots slots_injective.2.2 (r 0) r2 (by simp [r2,moveSlots,writeSlots,Function.update])
  have hfinal : Function.update (Function.update r2 (writeSlots 0) []) (writeSlots 1)
      (encodeWord (r 0)++r2 (writeSlots 1))=resultRegisters r := by
    funext i
    fin_cases i <;> simp [r2,r1,resultRegisters,copyRegisters,copySlots,moveSlots,writeSlots,Function.update]
  rw [hfinal] at hwrite
  have hafter := sequence_eval move write _ _ _ _ _ hmove hwrite
  have hall := sequence_eval copy afterCopy _ _ _ _ _ hcopy hafter
  have hclock : (r (copySlots 1)).length+(r (copySlots 2)).length+7*(r (copySlots 0)).length+10+
      ((2*(r 0).length+2)+(3*(r 0).length+3)+1)+1=clock r := by
    simp only [copySlots,clock,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    omega
  rw [hclock] at hall
  rw [show program.start=.first copy.start from rfl]
  simpa only [program,copy,WordConfig.mapState] using hall

def framedResult {K : Nat} (slot : Fin 4 → Fin (K+1)) (r : RegisterFile K) : RegisterFile K :=
  Function.update (Function.update (Function.update r (slot 2) []) (slot 3) [])
    (slot 1) (encodeWord (r (slot 0))++r (slot 1))

theorem eval_encode_saved {K : Nat} (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) :
    (program.mapRegisters slot).eval ((r (slot 2)).length+(r (slot 3)).length+12*(r (slot 0)).length+17)
      ⟨program.start,r⟩=some ⟨.second (.second .halt),framedResult slot r⟩ := by
  let small : RegisterFile 3 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hfinal : Function.extend slot (resultRegisters small) r=framedResult slot r := by
    unfold resultRegisters
    rw [← update_extend_registers slot hi,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have he := eval_mapRegisters program slot hi r (clock small) ⟨program.start,small⟩
  rw [eval_encode,Option.map_some] at he
  simpa only [WordConfig.mapRegisters,hembed,hfinal,clock,small] using he

end QuartetApprox.TreeWordEncodeSaved
