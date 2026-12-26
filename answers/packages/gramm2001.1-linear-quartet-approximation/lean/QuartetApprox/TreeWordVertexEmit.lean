module
public import QuartetApprox.TreeWordEncodeSaved
public import QuartetApprox.MachineWordBits
@[expose] public section
namespace QuartetApprox.TreeWordVertexEmit
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def copySlots : Fin 3 → Fin 4 := ![0,1,2]
def writeSlots : Fin 2 → Fin 4 := ![1,2]
def moveSlots : Fin 2 → Fin 4 := ![2,3]
def copy := copyProgram copySlots
def addOne := WordPush.program (1 : Fin 4) true
def write := WordWrite.program.mapRegisters writeSlots
def move := WordMove.program.mapRegisters moveSlots
def tailProgram := sequence write move
def middle := sequence addOne tailProgram
def program := sequence copy middle

def registers (x : Nat) (r : RegisterFile 3) :=
  Function.update (Function.update (Function.update r 1 []) 2 []) 3
    ((encodeWord (unary (x+1))).reverse++r 3)
def clock (x : Nat) (r : RegisterFile 3) := (r 1).length+(r 2).length+14*x+29

/-- Emit one actual optionCode leaf label x+1 in the vertices stream,
using real copy, push, self-delimiting write and reverse-move programs. -/
theorem eval_emit (x : Nat) (r : RegisterFile 3) (h0 : r 0=unary x) :
    program.eval (clock x r) ⟨program.start,r⟩=
      some ⟨.second (.second (.second .halt)),registers x r⟩ := by
  let r0 := copyRegisters copySlots r
  let r1 := Function.update r0 (1 : Fin 4) (unary (x+1))
  let r2 := Function.update (Function.update r1 (1 : Fin 4) []) 2 (encodeWord (unary (x+1)))
  have hcopy : copy.eval ((r 1).length+(r 2).length+7*x+10) ⟨copy.start,r⟩=
      some ⟨.second (.second .halt),r0⟩ := by
    simpa [copy,copySlots,h0,TreeWordRelabel.unary_length,r0] using copyProgram_eval copySlots (by decide) r
  have hpush : addOne.eval 2 ⟨addOne.start,r0⟩=some ⟨true,r1⟩ := by
    rw [show addOne.start=false from rfl]
    simpa [addOne,r0,r1,copyRegisters,copySlots,Function.update,h0,TreeWordRelabel.unary_succ]
      using WordPush.eval_push (1 : Fin 4) true r0
  have hwrite : write.eval (3*(x+1)+3) ⟨write.start,r1⟩=some ⟨.halt,r2⟩ := by
    rw [show write.start=.delimiter from rfl]
    have hw : r1 (writeSlots 0)=(unary (x+1)).reverse := by
      simp [r1,writeSlots,unary]
    simpa [write,writeSlots,r2,r1,r0,copyRegisters,copySlots,Function.update,TreeWordRelabel.unary_length]
      using TreeWordEncodeSaved.write_saved writeSlots (by decide) (unary (x+1)) r1 hw
  have hmove : move.eval (2*(encodeWord (unary (x+1))).length+2) ⟨move.start,r2⟩=
      some ⟨.halt,registers x r⟩ := by
    rw [show move.start=.read from rfl]
    have he := TreeWordEncodeSaved.move_saved moveSlots (by decide) (encodeWord (unary (x+1))) (r 3) r2
      (by simp [r2,moveSlots,Function.update])
      (by simp [r2,r1,r0,moveSlots,copyRegisters,copySlots,Function.update])
    have hf : Function.update (Function.update r2 (moveSlots 0) []) (moveSlots 1)
        ((encodeWord (unary (x+1))).reverse++r 3)=registers x r := by
      funext i
      fin_cases i <;> simp [r2,r1,r0,moveSlots,copyRegisters,copySlots,registers,Function.update]
    rw [hf] at he
    simpa only [move] using he
  have ht := sequence_eval write move _ _ _ _ _ hwrite hmove
  have hm := sequence_eval addOne tailProgram _ _ _ _ _ hpush ht
  have h := sequence_eval copy middle _ _ _ _ _ hcopy hm
  have hc : (r 1).length+(r 2).length+7*x+10+
      (2+((3*(x+1)+3)+(2*(encodeWord (unary (x+1))).length+2)+1)+1)+1=clock x r := by
    rw [encodeWord_length,TreeWordRelabel.unary_length]
    dsimp only [clock]
    omega
  rw [hc] at h
  rw [show program.start=.first copy.start from rfl]
  simpa only [program,WordConfig.mapState] using h

def framedResult {K : Nat} (slot : Fin 4 → Fin (K+1)) (x : Nat) (r : RegisterFile K) :=
  Function.update (Function.update (Function.update r (slot 1) []) (slot 2) []) (slot 3)
    ((encodeWord (unary (x+1))).reverse++r (slot 3))

theorem eval_emit_saved {K : Nat} (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (x : Nat) (r : RegisterFile K) (h0 : r (slot 0)=unary x) :
    (program.mapRegisters slot).eval ((r (slot 1)).length+(r (slot 2)).length+14*x+29)
      ⟨program.start,r⟩=some ⟨.second (.second (.second .halt)),framedResult slot x r⟩ := by
  let small : RegisterFile 3 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hfinal : Function.extend slot (registers x small) r=framedResult slot x r := by
    unfold registers
    rw [← update_extend_registers slot hi,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have h := eval_mapRegisters program slot hi r (clock x small) ⟨program.start,small⟩
  rw [eval_emit x small h0,Option.map_some] at h
  simpa only [WordConfig.mapRegisters,hembed,hfinal,clock,small] using h

end QuartetApprox.TreeWordVertexEmit
