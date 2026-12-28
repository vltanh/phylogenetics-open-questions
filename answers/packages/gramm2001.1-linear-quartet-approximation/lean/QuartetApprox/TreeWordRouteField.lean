module
public import QuartetApprox.TreeWordConstant
public import QuartetApprox.TreeWordEncodeSaved
@[expose] public section
namespace QuartetApprox.TreeWordRouteField
open WordProgram
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def word (keep : Bool) (source : List Bool) : List Bool := if keep then true::source else []

def encoder (keep : Bool) :=
  if keep then TreeWordEncodeSaved.program else
    { TreeWordEncodeSaved.program with code := fun _ => .halt }

def bitHead (keep : Bool) : WordProgram 3 (Fin 3) where
  start := 0
  code q := if q=0 then .push 1 keep (if keep then 1 else 2)
    else if q=1 then .push 1 true 2 else .halt

def program (keep : Bool) := sequence (encoder keep) (bitHead keep)

def registers (keep : Bool) (r : RegisterFile 3) : RegisterFile 3 :=
  Function.update (Function.update (Function.update r 2 []) 3 []) 1
    (encodeWord (word keep (r 0))++r 1)

def clock (keep : Bool) (r : RegisterFile 3) := if keep then 12*(r 0).length+21 else 5

theorem eval_bitHead (keep : Bool) (r : RegisterFile 3) :
    (bitHead keep).eval 3 ⟨(bitHead keep).start,r⟩=
      some ⟨2,Function.update r 1 (if keep then true::true::r 1 else false::r 1)⟩ := by
  cases keep <;> simp [bitHead,eval,step,Function.update_idem]

/-- Emit a genuine marked-label field. A retained actual label is x+1;
the missing lower subtree is the empty unary word, hence label0. -/
theorem eval_field (keep : Bool) (r : RegisterFile 3) (h2 : r 2=[]) (h3 : r 3=[]) :
    (program keep).eval (clock keep r) ⟨(program keep).start,r⟩=
      some ⟨.second 2,registers keep r⟩ := by
  cases keep with
  | true =>
    have he := TreeWordEncodeSaved.eval_encode r
    have he' : (encoder true).eval (12*(r 0).length+17) ⟨(encoder true).start,r⟩=
        some ⟨.second (.second .halt),TreeWordEncodeSaved.resultRegisters r⟩ := by
      simpa only [encoder,ite_true,TreeWordEncodeSaved.clock,h2,h3,List.length_nil,Nat.zero_add] using he
    have hp := eval_bitHead true (TreeWordEncodeSaved.resultRegisters r)
    have hf : Function.update (TreeWordEncodeSaved.resultRegisters r) 1
        (if true=true then true::true::TreeWordEncodeSaved.resultRegisters r 1
          else false::TreeWordEncodeSaved.resultRegisters r 1)=registers true r := by
      funext i
      fin_cases i <;> simp [registers,word,TreeWordEncodeSaved.resultRegisters,Function.update]
    rw [hf] at hp
    have h := sequence_eval (encoder true) (bitHead true) _ _ _ _ _ he' hp
    rw [show (program true).start=.first (encoder true).start from rfl]
    convert h using 1 <;> simp only [clock,ite_true,program,WordConfig.mapState]
  | false =>
    have he : (encoder false).eval 1 ⟨(encoder false).start,r⟩=
        some ⟨(encoder false).start,r⟩ := rfl
    have hp := eval_bitHead false r
    have hf : Function.update r 1 (if false=true then true::true::r 1 else false::r 1)=registers false r := by
      funext i
      fin_cases i <;> simp [registers,word,Function.update,h2,h3]
    rw [hf] at hp
    have h := sequence_eval (encoder false) (bitHead false) _ _ _ _ _ he hp
    rw [show (program false).start=.first (encoder false).start from rfl]
    simpa only [clock,Bool.false_eq_true,ite_false,program,WordConfig.mapState] using h

def framedResult {K : Nat} (slot : Fin 4 → Fin (K+1)) (keep : Bool) (r : RegisterFile K) :=
  Function.update (Function.update (Function.update r (slot 2) []) (slot 3) []) (slot 1)
    (encodeWord (word keep (r (slot 0)))++r (slot 1))

theorem eval_field_saved {K : Nat} (slot : Fin 4 → Fin (K+1)) (hi : Function.Injective slot)
    (keep : Bool) (r : RegisterFile K) (h2 : r (slot 2)=[]) (h3 : r (slot 3)=[]) :
    ((program keep).mapRegisters slot).eval (if keep then 12*(r (slot 0)).length+21 else 5)
      ⟨(program keep).start,r⟩=some ⟨.second 2,framedResult slot keep r⟩ := by
  let small : RegisterFile 3 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hfinal : Function.extend slot (registers keep small) r=framedResult slot keep r := by
    unfold registers
    rw [← update_extend_registers slot hi,← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have h := eval_mapRegisters (program keep) slot hi r (clock keep small) ⟨(program keep).start,small⟩
  rw [eval_field keep small h2 h3,Option.map_some] at h
  simpa only [WordConfig.mapRegisters,hembed,hfinal,clock,small] using h

theorem unary_field (keep : Bool) (x : Nat) :
    word keep (TreeWordRelabel.unary x)=TreeWordRelabel.unary (if keep then x+1 else 0) := by
  cases keep <;> simp [word,TreeWordRelabel.unary_succ,TreeWordRelabel.unary_zero]

end QuartetApprox.TreeWordRouteField
