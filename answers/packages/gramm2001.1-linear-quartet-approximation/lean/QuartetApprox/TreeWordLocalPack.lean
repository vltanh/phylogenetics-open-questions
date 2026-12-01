module
public import QuartetApprox.TreeWordEncodeSaved
@[expose] public section
namespace QuartetApprox.TreeWordLocalPack
open WordProgram
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def source (i : Fin 2) : Fin 5 := ⟨i.val,by omega⟩
def slots (i : Fin 2) : Fin 4 → Fin 5 := ![source i,2,3,4]
theorem slots_injective (i : Fin 2) : Function.Injective (slots i) := by fin_cases i <;> decide
def field (i : Fin 2) := TreeWordEncodeSaved.program.mapRegisters (slots i)
def fields := sequence (field 1) (field 0)
def program := sequence (clearProgram (2 : Fin 5)) fields

def fieldRegisters (i : Fin 2) (r : RegisterFile 4) :=
  Function.update (Function.update (Function.update r 3 []) 4 []) 2 (encodeWord (r (source i))++r 2)
def registers (r : RegisterFile 4) :=
  Function.update (Function.update (Function.update r 3 []) 4 []) 2 (encodeWords [r 0,r 1])
def clock (r : RegisterFile 4) :=
  (r 2).length+(r 3).length+(r 4).length+12*((r 0).length+(r 1).length)+38

theorem field_eval (i : Fin 2) (r : RegisterFile 4) :
    (field i).eval ((r 3).length+(r 4).length+12*(r (source i)).length+17)
      ⟨(field i).start,r⟩=some ⟨.second (.second .halt),fieldRegisters i r⟩ := by
  rw [show (field i).start=TreeWordEncodeSaved.program.start from rfl]
  simpa only [field,slots,TreeWordEncodeSaved.framedResult,Matrix.cons_val,fieldRegisters] using
    TreeWordEncodeSaved.eval_encode_saved (slots i) (slots_injective i) r

/-- Join the literal vertices and request streams into the backend's
two-word input format, preserving both saved constituent streams. -/
theorem eval_pack (r : RegisterFile 4) :
    program.eval (clock r) ⟨program.start,r⟩=
      some ⟨.second (.second (.second (.second .halt))),registers r⟩ := by
  let r0 := Function.update r (2 : Fin 5) []
  let r1 := fieldRegisters 1 r0
  have hc := eval_clearProgram (2 : Fin 5) r
  have h1 : (field 1).eval ((r 3).length+(r 4).length+12*(r 1).length+17)
      ⟨(field 1).start,r0⟩=some ⟨.second (.second .halt),r1⟩ := by
    simpa [r0,r1,source,Function.update] using field_eval 1 r0
  have h0 : (field 0).eval (12*(r 0).length+17) ⟨(field 0).start,r1⟩=
      some ⟨.second (.second .halt),fieldRegisters 0 r1⟩ := by
    simpa [r0,r1,source,fieldRegisters,Function.update] using field_eval 0 r1
  have hf := sequence_eval (field 1) (field 0) _ _ _ _ _ h1 h0
  have h := sequence_eval (clearProgram (2 : Fin 5)) fields _ _ _ _ _ hc hf
  have hreg : fieldRegisters 0 r1=registers r := by
    funext i
    fin_cases i <;> simp [r1,r0,fieldRegisters,registers,source,Function.update,encodeWords_cons]
  rw [hreg] at h
  have hclock : (r 2).length+2+
      (((r 3).length+(r 4).length+12*(r 1).length+17)+(12*(r 0).length+17)+1)+1=clock r := by
    dsimp only [clock]; omega
  rw [hclock] at h
  rw [show program.start=.first false from rfl]
  simpa only [program,WordConfig.mapState] using h

def framedResult {K : Nat} (slot : Fin 5 → Fin (K+1)) (r : RegisterFile K) :=
  Function.update (Function.update (Function.update r (slot 3) []) (slot 4) []) (slot 2)
    (encodeWords [r (slot 0),r (slot 1)])

theorem eval_pack_saved {K : Nat} (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) :
    (program.mapRegisters slot).eval
      ((r (slot 2)).length+(r (slot 3)).length+(r (slot 4)).length+
        12*((r (slot 0)).length+(r (slot 1)).length)+38)
      ⟨program.start,r⟩=some ⟨.second (.second (.second (.second .halt))),framedResult slot r⟩ := by
  let small : RegisterFile 4 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hfinal : Function.extend slot (registers small) r=framedResult slot r := by
    unfold registers
    rw [← update_extend_registers slot hi,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have h := eval_mapRegisters program slot hi r (clock small) ⟨program.start,small⟩
  rw [eval_pack,Option.map_some] at h
  simpa only [WordConfig.mapRegisters,hembed,hfinal,clock,small] using h

theorem wire (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat)
    (requests : List (Request Nat)) (e : Finset Nat) :
    encodeWords [encodeWords ((TreeWordLocalInput.vertices extra loc e).map TreeWordRelabel.unary),
      encodeWords ((TreeWordLocalInput.requests B extra loc requests e).map TreeWordLocalInput.requestWord)]=
      TreeWordLocalInput.inputWord B extra loc requests e := rfl

end QuartetApprox.TreeWordLocalPack
