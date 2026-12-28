module
public import QuartetApprox.TreeWordEncodeSaved
@[expose] public section
namespace QuartetApprox.TreeWordRequestPack
open WordProgram
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def source (i : Fin 4) : Fin 7 := ⟨i.val,by omega⟩
def slots (i : Fin 4) : Fin 4 → Fin 7 := ![source i,4,5,6]
theorem slots_injective (i : Fin 4) : Function.Injective (slots i) := by fin_cases i <;> decide

def field (i : Fin 4) := TreeWordEncodeSaved.program.mapRegisters (slots i)
def last := sequence (field 1) (field 0)
def middle := sequence (field 2) last
def program := sequence (field 3) middle

def fieldRegisters (i : Fin 4) (r : RegisterFile 6) : RegisterFile 6 :=
  Function.update (Function.update (Function.update r 5 []) 6 []) 4 (encodeWord (r (source i))++r 4)

theorem field_eval (i : Fin 4) (r : RegisterFile 6) :
    (field i).eval ((r 5).length+(r 6).length+12*(r (source i)).length+17)
      ⟨(field i).start,r⟩=some ⟨.second (.second .halt),fieldRegisters i r⟩ := by
  rw [show (field i).start=TreeWordEncodeSaved.program.start from rfl]
  simpa only [field,slots,TreeWordEncodeSaved.framedResult,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val,fieldRegisters] using TreeWordEncodeSaved.eval_encode_saved (slots i) (slots_injective i) r

def resultRegisters (r : RegisterFile 6) : RegisterFile 6 :=
  Function.update (Function.update (Function.update r 5 []) 6 []) 4
    (encodeWords [r 0,r 1,r 2,r 3]++r 4)
def clock (r : RegisterFile 6) : Nat :=
  (r 5).length+(r 6).length+12*((r 0).length+(r 1).length+(r 2).length+(r 3).length)+71

/-- Build the complete four-field request record in the agreed internal
format, preserving all four saved unary fields and clearing both work words. -/
theorem eval_pack (r : RegisterFile 6) :
    program.eval (clock r) ⟨program.start,r⟩=
      some ⟨.second (.second (.second (.second (.second .halt)))),resultRegisters r⟩ := by
  let r1 := fieldRegisters 3 r
  let r2 := fieldRegisters 2 r1
  let r3 := fieldRegisters 1 r2
  have h3 := field_eval 3 r
  have h2 : (field 2).eval (12*(r 2).length+17) ⟨(field 2).start,r1⟩=
      some ⟨.second (.second .halt),r2⟩ := by simpa [r1,r2,fieldRegisters,source,Function.update] using field_eval 2 r1
  have h1 : (field 1).eval (12*(r 1).length+17) ⟨(field 1).start,r2⟩=
      some ⟨.second (.second .halt),r3⟩ := by simpa [r2,r1,r3,fieldRegisters,source,Function.update] using field_eval 1 r2
  have h0 : (field 0).eval (12*(r 0).length+17) ⟨(field 0).start,r3⟩=
      some ⟨.second (.second .halt),fieldRegisters 0 r3⟩ := by simpa [r3,r2,r1,fieldRegisters,source,Function.update] using field_eval 0 r3
  have hlast := sequence_eval (field 1) (field 0) _ _ _ _ _ h1 h0
  have hmiddle := sequence_eval (field 2) last _ _ _ _ _ h2 hlast
  have hall := sequence_eval (field 3) middle _ _ _ _ _ h3 hmiddle
  have hfinal : fieldRegisters 0 r3=resultRegisters r := by
    funext j
    fin_cases j <;> simp [r3,r2,r1,fieldRegisters,source,resultRegisters,Function.update,encodeWords_cons,List.append_assoc]
  rw [hfinal] at hall
  have hclock : (r 5).length+(r 6).length+12*(r (source 3)).length+17+
      ((12*(r 2).length+17)+((12*(r 1).length+17)+(12*(r 0).length+17)+1)+1)+1=clock r := by
    simp only [show source 3=(3 : Fin 7) from rfl,clock]
    omega
  rw [hclock] at hall
  rw [show program.start=.first (field 3).start from rfl]
  simpa only [program,WordConfig.mapState] using hall

def framedResult {K : Nat} (slot : Fin 7 → Fin (K+1)) (r : RegisterFile K) : RegisterFile K :=
  Function.update (Function.update (Function.update r (slot 5) []) (slot 6) []) (slot 4)
    (encodeWords [r (slot 0),r (slot 1),r (slot 2),r (slot 3)]++r (slot 4))

theorem eval_pack_saved {K : Nat} (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) :
    (program.mapRegisters slot).eval ((r (slot 5)).length+(r (slot 6)).length+
      12*((r (slot 0)).length+(r (slot 1)).length+(r (slot 2)).length+(r (slot 3)).length)+71)
      ⟨program.start,r⟩=
      some ⟨.second (.second (.second (.second (.second .halt)))),framedResult slot r⟩ := by
  let small : RegisterFile 6 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hfinal : Function.extend slot (resultRegisters small) r=framedResult slot r := by
    unfold resultRegisters
    rw [← update_extend_registers slot hi,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have he := eval_mapRegisters program slot hi r (clock small) ⟨program.start,small⟩
  rw [eval_pack,Option.map_some] at he
  simpa only [WordConfig.mapRegisters,hembed,hfinal,clock,small] using he

theorem packed_request (r : Request Nat) :
    encodeWords [TreeWordRelabel.unary r.close₁,TreeWordRelabel.unary r.close₂,
      TreeWordRelabel.unary r.far,TreeWordRelabel.unary r.weight]=TreeWordLocalInput.requestWord r := rfl

end QuartetApprox.TreeWordRequestPack
