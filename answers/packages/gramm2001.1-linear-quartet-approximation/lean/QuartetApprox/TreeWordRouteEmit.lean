module
public import QuartetApprox.TreeWordRouteRecord
public import QuartetApprox.TreeWordRouteClasses
@[expose] public section
namespace QuartetApprox.TreeWordRouteEmit
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def firstSlots : Fin 2 → Fin 7 := ![3,4]
def writeSlots : Fin 2 → Fin 7 := ![4,5]
def lastSlots : Fin 2 → Fin 7 := ![5,6]
theorem slots_injective : Function.Injective firstSlots ∧ Function.Injective writeSlots ∧
    Function.Injective lastSlots := by decide

def firstMove := WordMove.program.mapRegisters firstSlots
def write := WordWrite.program.mapRegisters writeSlots
def lastMove := WordMove.program.mapRegisters lastSlots
def afterMove := sequence write lastMove
def emit := sequence firstMove afterMove
def program (keep : Fin 3 → Bool) := sequence (TreeWordRouteRecord.program keep) emit

def emittedRegisters (word : List Bool) (r : RegisterFile 6) :=
  Function.update (Function.update (Function.update (Function.update r 3 []) 4 []) 5 []) 6
    ((encodeWord word).reverse++r 6)

theorem eval_emit (word : List Bool) (r : RegisterFile 6)
    (h3 : r 3=word) (h4 : r 4=[]) (h5 : r 5=[]) :
    emit.eval (9*word.length+11) ⟨emit.start,r⟩=
      some ⟨.second (.second .halt),emittedRegisters word r⟩ := by
  let r1 := Function.update (Function.update r 3 []) 4 word.reverse
  let r2 := Function.update (Function.update r1 4 []) 5 (encodeWord word)
  have hfirst : firstMove.eval (2*word.length+2) ⟨firstMove.start,r⟩=some ⟨.halt,r1⟩ := by
    rw [show firstMove.start=.read from rfl]
    simpa only [firstMove,firstSlots,Matrix.cons_val_zero,Matrix.cons_val_one,List.append_nil,r1]
      using TreeWordEncodeSaved.move_saved firstSlots slots_injective.1 word [] r h3 h4
  have hwrite : write.eval (3*word.length+3) ⟨write.start,r1⟩=some ⟨.halt,r2⟩ := by
    rw [show write.start=.delimiter from rfl]
    have h := TreeWordEncodeSaved.write_saved writeSlots slots_injective.2.1 word r1
      (by simp [r1,writeSlots,Function.update])
    simpa [write,writeSlots,r2,r1,Function.update,h5] using h
  have hlast : lastMove.eval (2*(encodeWord word).length+2) ⟨lastMove.start,r2⟩=
      some ⟨.halt,emittedRegisters word r⟩ := by
    rw [show lastMove.start=.read from rfl]
    have h := TreeWordEncodeSaved.move_saved lastSlots slots_injective.2.2
      (encodeWord word) (r 6) r2 (by simp [r2,lastSlots,Function.update])
      (by simp [r2,r1,lastSlots,Function.update])
    have hf : Function.update (Function.update r2 (lastSlots 0) []) (lastSlots 1)
        ((encodeWord word).reverse++r 6)=emittedRegisters word r := by
      funext i
      fin_cases i <;> simp [r2,r1,lastSlots,emittedRegisters,Function.update]
    rw [hf] at h
    simpa only [lastMove] using h
  have hafter := sequence_eval write lastMove _ _ _ _ _ hwrite hlast
  have h := sequence_eval firstMove afterMove _ _ _ _ _ hfirst hafter
  have hc : (2*word.length+2)+((3*word.length+3)+(2*(encodeWord word).length+2)+1)+1=
      9*word.length+11 := by rw [encodeWord_length]; omega
  rw [hc] at h
  rw [show emit.start=.first firstMove.start from rfl]
  simpa only [emit,WordConfig.mapState] using h

def resultRegisters (keep : Fin 3 → Bool) (r : RegisterFile 6) :=
  emittedRegisters (TreeWordRouteRecord.record keep r) r
def clock (keep : Fin 3 → Bool) (r : RegisterFile 6) :=
  TreeWordRouteRecord.clock r+9*(TreeWordRouteRecord.record keep r).length+12

/-- Emit one exact nested request word in reverse bit order, the stream
accumulator convention, then clear all three private words. -/
theorem eval_record (keep : Fin 3 → Bool) (r : RegisterFile 6)
    (h3 : r 3=[]) (h4 : r 4=[]) (h5 : r 5=[]) :
    (program keep).eval (clock keep r) ⟨(program keep).start,r⟩=
      some ⟨.second (.second (.second .halt)),resultRegisters keep r⟩ := by
  have hr := TreeWordRouteRecord.eval_record keep r h3 h4 h5
  have he := eval_emit (TreeWordRouteRecord.record keep r) (TreeWordRouteRecord.registers keep r)
    (by simp [TreeWordRouteRecord.registers,Function.update])
    (by simp [TreeWordRouteRecord.registers,Function.update])
    (by simp [TreeWordRouteRecord.registers,Function.update])
  have hf : emittedRegisters (TreeWordRouteRecord.record keep r) (TreeWordRouteRecord.registers keep r)=
      resultRegisters keep r := by
    funext i
    fin_cases i <;> simp [resultRegisters,emittedRegisters,TreeWordRouteRecord.registers,Function.update]
  rw [hf] at he
  have h := sequence_eval (TreeWordRouteRecord.program keep) emit _ _ _ _ _ hr he
  have hc : TreeWordRouteRecord.clock r+(9*(TreeWordRouteRecord.record keep r).length+11)+1=clock keep r := by
    dsimp only [clock]; omega
  rw [hc] at h
  rw [show (program keep).start=.first (TreeWordRouteRecord.program keep).start from rfl]
  simpa only [program,WordConfig.mapState] using h

theorem clock_poly (keep : Fin 3 → Bool) (r : RegisterFile 6) (S : Nat)
    (h0 : (r 0).length ≤ S) (h1 : (r 1).length ≤ S) (h2 : (r 2).length ≤ S) :
    clock keep r ≤ 200*(S+1) := by
  have hl := TreeWordRouteRecord.record_length keep r
  dsimp only [clock,TreeWordRouteRecord.clock]
  omega

theorem record_runs (keep : Fin 3 → Bool) (r : RegisterFile 6) (S : Nat)
    (h0 : (r 0).length ≤ S) (h1 : (r 1).length ≤ S) (h2 : (r 2).length ≤ S)
    (h3 : r 3=[]) (h4 : r 4=[]) (h5 : r 5=[]) :
    (program keep).Runs (200*(S+1)) r (fun final => final=resultRegisters keep r) := by
  have h : (program keep).Runs (clock keep r) r (fun final => final=resultRegisters keep r) :=
    ⟨_,eval_record keep r h3 h4 h5,rfl⟩
  exact h.mono (clock_poly keep r S h0 h1 h2)

theorem record_request (keep : Fin 3 → Bool) (x y z : Nat) (r : RegisterFile 6)
    (h0 : r 0=unary x) (h1 : r 1=unary y) (h2 : r 2=unary z) :
    TreeWordRouteRecord.record keep r=TreeWordLocalInput.requestWord
      ⟨if keep 0 then x+1 else 0,if keep 1 then y+1 else 0,if keep 2 then z+1 else 0,1⟩ := by
  simp only [TreeWordRouteRecord.record,h0,h1,h2,TreeWordRouteField.unary_field]
  rfl

end QuartetApprox.TreeWordRouteEmit
