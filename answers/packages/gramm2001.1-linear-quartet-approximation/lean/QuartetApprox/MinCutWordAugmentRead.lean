module
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.MinCut.Word.AugmentRead
open WordProgram
variable {K : Nat}

def program (slot : Fin 2 → Fin (K+1)) :=
  sequence (clearProgram (slot 1)) (WordRead.program.mapRegisters slot)

def output (slot : Fin 2 → Fin (K+1)) (word rest : List Bool) (r : RegisterFile K) :=
  Function.update (Function.update r (slot 0) rest) (slot 1) word.reverse

theorem read_eval (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (word rest : List Bool) (r : RegisterFile K) (source : r (slot 0)=encodeWord word++rest) :
    (program slot).eval ((r (slot 1)).length+3*word.length+5) ⟨(program slot).start,r⟩=
      some ⟨.second .halt,output slot word rest r⟩ := by
  let cleared := Function.update r (slot 1) []
  have hs : (![encodeWord word++rest,[]] : RegisterFile 1)=(fun i => cleared (slot i)) := by
    funext i
    fin_cases i
    · simpa [cleared,hi.ne (show (0 : Fin 2)≠1 by decide)] using source.symm
    · simp [cleared]
  have embedded : Function.extend slot ![encodeWord word++rest,[]] cleared=cleared := by
    rw [hs]
    exact extend_registerFile_self slot hi cleared
  have hfinal : Function.extend slot ![rest,word.reverse] cleared=output slot word rest r := by
    have hv : (![rest,word.reverse] : RegisterFile 1)=
        Function.update (Function.update ![encodeWord word++rest,[]] 0 rest) 1 word.reverse := by
      funext i; fin_cases i <;> simp
    rw [hv,← update_extend_registers slot hi,← update_extend_registers slot hi,embedded]
    funext j
    by_cases hj1 : j=slot 1
    · subst j; simp [output]
    by_cases hj0 : j=slot 0
    · subst j; simp [output,cleared,hi.ne (show (0 : Fin 2)≠1 by decide)]
    · simp [output,cleared,Function.update_of_ne hj0,Function.update_of_ne hj1]
  have hr := eval_mapRegisters WordRead.program slot hi cleared (3*word.length+2)
    ⟨.read,![encodeWord word++rest,[]]⟩
  rw [WordRead.eval_read,Option.map_some] at hr
  have hr' : (WordRead.program.mapRegisters slot).eval (3*word.length+2) ⟨.read,cleared⟩=
      some ⟨.halt,output slot word rest r⟩ := by
    simpa only [WordConfig.mapRegisters,embedded,hfinal] using hr
  have hc := eval_clearProgram (slot 1) r
  have hall := sequence_eval (clearProgram (slot 1)) (WordRead.program.mapRegisters slot) _ _ _ _ _ hc hr'
  convert hall using 1
  · simp only [program,WordProgram.sequence,WordConfig.mapState]
    congr 1
    omega
  · simp only [WordConfig.mapState]

theorem output_frame (slot : Fin 2 → Fin (K+1)) (word rest : List Bool) (r : RegisterFile K)
    (j : Fin (K+1)) (h0 : j≠slot 0) (h1 : j≠slot 1) : output slot word rest r j=r j := by
  simp only [output,Function.update_of_ne h0,Function.update_of_ne h1]

theorem read_runs (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (word rest : List Bool) (r : RegisterFile K) (S : Nat) (bound : WordBound S r)
    (source : r (slot 0)=encodeWord word++rest) :
    (program slot).Runs (5*(S+1)) r (fun final =>
      final (slot 0)=rest ∧ final (slot 1)=word.reverse ∧
      (∀ j,j≠slot 0 → j≠slot 1 → final j=r j) ∧ WordBound S final) := by
  have he := read_eval slot hi word rest r source
  have lengths := bound (slot 0)
  rw [source,List.length_append,encodeWord_length] at lengths
  have hr : (program slot).Runs ((r (slot 1)).length+3*word.length+5) r (fun final =>
      final (slot 0)=rest ∧ final (slot 1)=word.reverse ∧
      (∀ j,j≠slot 0 → j≠slot 1 → final j=r j) ∧ WordBound S final) := by
    refine ⟨_,he,?_,?_,output_frame slot word rest r,?_⟩
    · simp only [output,Function.update_of_ne (hi.ne (show (0 : Fin 2)≠1 by decide)),Function.update_self]
    · exact Function.update_self _ _ _
    · exact (bound.update _ _ _ rest (by omega)).update _ _ _ word.reverse (by simp; omega)
  exact hr.mono (by have h := bound (slot 1); omega)

end QuartetApprox.MinCut.Word.AugmentRead
