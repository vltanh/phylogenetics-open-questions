module
public import QuartetApprox.TreeWordRouteField
@[expose] public section
namespace QuartetApprox.TreeWordRouteRecord
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def source (i : Fin 3) : Fin 7 := ⟨i.val,by omega⟩
def slots (i : Fin 3) : Fin 4 → Fin 7 := ![source i,3,4,5]
theorem slots_injective (i : Fin 3) : Function.Injective (slots i) := by fin_cases i <;> decide

def weight := TreeWordConstant.program (encodeWord (unary 1)) (3 : Fin 7)
def field (keep : Fin 3 → Bool) (i : Fin 3) :=
  (TreeWordRouteField.program (keep i)).mapRegisters (slots i)
def last (keep : Fin 3 → Bool) := sequence (field keep 1) (field keep 0)
def middle (keep : Fin 3 → Bool) := sequence (field keep 2) (last keep)
def program (keep : Fin 3 → Bool) := sequence weight (middle keep)

def fieldRegisters (keep : Fin 3 → Bool) (i : Fin 3) (r : RegisterFile 6) :=
  Function.update (Function.update (Function.update r 4 []) 5 []) 3
    (encodeWord (TreeWordRouteField.word (keep i) (r (source i)))++r 3)

theorem field_eval (keep : Fin 3 → Bool) (i : Fin 3) (r : RegisterFile 6)
    (h4 : r 4=[]) (h5 : r 5=[]) :
    (field keep i).eval (12*(r (source i)).length+21) ⟨(field keep i).start,r⟩=
      some ⟨.second 2,fieldRegisters keep i r⟩ := by
  have h := TreeWordRouteField.eval_field_saved (slots i) (slots_injective i) (keep i) r h4 h5
  have bound : (if keep i then 12*(r (source i)).length+21 else 5) ≤ 12*(r (source i)).length+21 := by
    split_ifs <;> omega
  have hp := ((TreeWordRouteField.program (keep i)).mapRegisters (slots i)).eval_add_fuel _
    ((12*(r (source i)).length+21)-(if keep i then 12*(r (source i)).length+21 else 5)) _ _ h
  rw [show (field keep i).start=(TreeWordRouteField.program (keep i)).start from rfl]
  simpa only [Nat.add_sub_of_le bound,field,slots,TreeWordRouteField.framedResult,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,fieldRegisters] using hp

def record (keep : Fin 3 → Bool) (r : RegisterFile 6) := encodeWords
  [TreeWordRouteField.word (keep 0) (r 0),TreeWordRouteField.word (keep 1) (r 1),
    TreeWordRouteField.word (keep 2) (r 2),unary 1]

def registers (keep : Fin 3 → Bool) (r : RegisterFile 6) :=
  Function.update (Function.update (Function.update r 4 []) 5 []) 3 (record keep r)

def clock (r : RegisterFile 6) := 12*((r 0).length+(r 1).length+(r 2).length)+70

/-- Construct the exact four-field marked request record with unit weight,
preserving every saved query coordinate and the external accumulation word. -/
theorem eval_record (keep : Fin 3 → Bool) (r : RegisterFile 6)
    (h3 : r 3=[]) (h4 : r 4=[]) (h5 : r 5=[]) :
    (program keep).eval (clock r) ⟨(program keep).start,r⟩=
      some ⟨.second (.second (.second (.second 2))),registers keep r⟩ := by
  let r0 := Function.update r 3 (encodeWord (unary 1))
  let r1 := fieldRegisters keep 2 r0
  let r2 := fieldRegisters keep 1 r1
  have hw : weight.eval 4 ⟨weight.start,r⟩=some ⟨0,r0⟩ := by
    simpa [weight,unary,encodeWord,h3,r0] using TreeWordConstant.eval_prepend (encodeWord (unary 1)) (3 : Fin 7) r
  have h2 : (field keep 2).eval (12*(r 2).length+21) ⟨(field keep 2).start,r0⟩=some ⟨.second 2,r1⟩ := by
    simpa [r0,r1,source,Function.update] using field_eval keep 2 r0
      (by simp [r0,Function.update,h4]) (by simp [r0,Function.update,h5])
  have h1 : (field keep 1).eval (12*(r 1).length+21) ⟨(field keep 1).start,r1⟩=some ⟨.second 2,r2⟩ := by
    simpa [r0,r1,r2,source,fieldRegisters,Function.update] using field_eval keep 1 r1
      (by simp [r1,fieldRegisters,Function.update]) (by simp [r1,fieldRegisters,Function.update])
  have h0 : (field keep 0).eval (12*(r 0).length+21) ⟨(field keep 0).start,r2⟩=
      some ⟨.second 2,fieldRegisters keep 0 r2⟩ := by
    simpa [r0,r1,r2,source,fieldRegisters,Function.update] using field_eval keep 0 r2
      (by simp [r2,fieldRegisters,Function.update]) (by simp [r2,fieldRegisters,Function.update])
  have hlast := sequence_eval (field keep 1) (field keep 0) _ _ _ _ _ h1 h0
  have hmid := sequence_eval (field keep 2) (last keep) _ _ _ _ _ h2 hlast
  have h := sequence_eval weight (middle keep) _ _ _ _ _ hw hmid
  have hf : fieldRegisters keep 0 r2=registers keep r := by
    funext i
    fin_cases i <;> simp [r2,r1,r0,fieldRegisters,registers,record,source,Function.update,
      encodeWords_cons,List.append_assoc]
  rw [hf] at h
  have hc : 4+((12*(r 2).length+21)+((12*(r 1).length+21)+(12*(r 0).length+21)+1)+1)+1=clock r := by
    dsimp only [clock]
    omega
  rw [hc] at h
  rw [show (program keep).start=.first weight.start from rfl]
  simpa only [program,WordConfig.mapState] using h

theorem record_length (keep : Fin 3 → Bool) (r : RegisterFile 6) :
    (record keep r).length ≤ 2*((r 0).length+(r 1).length+(r 2).length)+12 := by
  have hw (i : Fin 3) : (TreeWordRouteField.word (keep i) (r (source i))).length ≤ (r (source i)).length+1 := by
    simp only [TreeWordRouteField.word]
    split_ifs <;> simp <;> omega
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  change (TreeWordRouteField.word (keep 0) (r 0)).length ≤ (r 0).length+1 at h0
  change (TreeWordRouteField.word (keep 1) (r 1)).length ≤ (r 1).length+1 at h1
  change (TreeWordRouteField.word (keep 2) (r 2)).length ≤ (r 2).length+1 at h2
  simp only [record,encodeWords_cons,encodeWords_nil,List.length_append,encodeWord_length,
    TreeWordRelabel.unary_length,List.length_nil]
  omega

end QuartetApprox.TreeWordRouteRecord
