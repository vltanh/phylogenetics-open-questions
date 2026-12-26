module
public import QuartetApprox.MinCutWordAdvanceData
public import QuartetApprox.MachineWordWrite
@[expose] public section
namespace QuartetApprox.MinCut.Word
open WordProgram
variable {K : Nat}

def prependProgram (slot : Fin 2 → Fin (K+1)) := WordWrite.program.mapRegisters slot
def prepended (slot : Fin 2 → Fin (K+1)) (word rest : List Bool) (r : RegisterFile K) :=
  Function.update (Function.update r (slot 0) []) (slot 1) (encodeWord word++rest)

theorem eval_prepend (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (word rest : List Bool) (r : RegisterFile K)
    (h0 : r (slot 0)=word.reverse) (h1 : r (slot 1)=rest) :
    (prependProgram slot).eval (3*word.length+3) ⟨.delimiter,r⟩=
      some ⟨.halt,prepended slot word rest r⟩ := by
  have hs : (![word.reverse,rest] : RegisterFile 1)=(fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
  have hin : Function.extend slot ![word.reverse,rest] r=r := by
    rw [hs]
    exact extend_registerFile_self slot hi r
  have hv : (![[],encodeWord word++rest] : RegisterFile 1)=
      Function.update (Function.update ![word.reverse,rest] 0 []) 1 (encodeWord word++rest) := by
    funext i
    fin_cases i <;> simp
  have hout : Function.extend slot ![[],encodeWord word++rest] r=prepended slot word rest r := by
    rw [hv,← update_extend_registers slot hi,← update_extend_registers slot hi,hin]
    rfl
  have he := eval_mapRegisters WordWrite.program slot hi r (3*word.length+3)
    ⟨.delimiter,![word.reverse,rest]⟩
  rw [WordWrite.eval_write] at he
  simpa only [prependProgram,WordConfig.mapRegisters,hin,hout,Option.map_some] using he

def writeAtProgram (slot : Fin 4 → Fin (K+1)) := WordArrayWrite.program.mapRegisters slot
noncomputable def writtenAt (slot : Fin 4 → Fin (K+1)) (before after : List (List Bool))
    (new : List Bool) (r : RegisterFile K) : RegisterFile K :=
  Function.extend slot ![encodeWords (before++new::after),[],[],[]] r

/-- The checked four-register writer transplanted into arbitrary caller
registers; the decomposition is actual array data, with no update oracle. -/
theorem eval_writeAt (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (old new : List Bool) (r : RegisterFile K)
    (h0 : r (slot 0)=encodeWords (before++old::after))
    (h1 : r (slot 1)=List.replicate before.length true) (h2 : r (slot 2)=new)
    (h3 : r (slot 3)=[]) :
    (writeAtProgram slot).eval (10*((encodeWords (before++old::after)).length+new.length+1))
        ⟨.check,r⟩=some ⟨.halt,writtenAt slot before after new r⟩ := by
  have hs : (![encodeWords (before++old::after),List.replicate before.length true,new,[]] : RegisterFile 3)=
      (fun i => r (slot i)) := by
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  have hin : Function.extend slot
      ![encodeWords (before++old::after),List.replicate before.length true,new,[]] r=r := by
    rw [hs]
    exact extend_registerFile_self slot hi r
  have he := eval_mapRegisters WordArrayWrite.program slot hi r
    (10*((encodeWords (before++old::after)).length+new.length+1))
    ⟨.check,![encodeWords (before++old::after),List.replicate before.length true,new,[]]⟩
  rw [WordArrayWrite.eval_write_linear] at he
  simpa only [writeAtProgram,WordConfig.mapRegisters,hin,writtenAt,Option.map_some] using he

theorem writtenAt_value (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (new : List Bool) (r : RegisterFile K) :
    writtenAt slot before after new r (slot 0)=encodeWords (before++new::after) :=
  hi.extend_apply _ _ _

theorem writtenAt_clear (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (before after : List (List Bool)) (new : List Bool) (r : RegisterFile K)
    (i : Fin 4) (nonzero : i≠0) : writtenAt slot before after new r (slot i)=[] := by
  rw [writtenAt,hi.extend_apply]
  fin_cases i <;> simp_all

theorem writtenAt_frame (slot : Fin 4 → Fin (K+1))
    (before after : List (List Bool)) (new : List Bool) (r : RegisterFile K)
    (j : Fin (K+1)) (outside : ¬∃ i,slot i=j) : writtenAt slot before after new r j=r j :=
  Function.extend_apply' _ _ _ outside

end QuartetApprox.MinCut.Word
