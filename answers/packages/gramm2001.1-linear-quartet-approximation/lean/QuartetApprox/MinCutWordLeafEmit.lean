module
public import QuartetApprox.MinCutWordStackRead
public import QuartetApprox.MachineWordBits
@[expose] public section
namespace QuartetApprox.MinCut.Word.LeafEmit
open WordProgram
variable {K : Nat}

def program (slot : Fin 2 → Fin (K+1)) := sequence (WordPush.program (slot 1) true)
  (sequence (addProgram slot) (WordPush.program (slot 1) false))

theorem runs_program (slot : Fin 2 → Fin (K+1)) (hi : Function.Injective slot)
    (x : Nat) (acc : List Bool) (r : RegisterFile K) (S : Nat) (size : WordBound S r)
    (label : r (slot 0)=List.replicate x true) (output : r (slot 1)=acc)
    (space : (outputCode (.tip x)).length+acc.length≤S) :
    (program slot).Runs (10*(S+1)) r (fun out => out (slot 0)=[] ∧
      out (slot 1)=(outputCode (.tip x)).reverse++acc ∧ WordBound S out ∧
      ∀ j,(¬∃ i,slot i=j) → out j=r j) := by
  let first := Function.update r (slot 1) (true::r (slot 1))
  have he1 := WordPush.eval_push (slot 1) true r
  have source : first (slot 0)=List.replicate x true := by
    simpa only [first,Function.update_of_ne (hi.ne (show (0 : Fin 2)≠1 by decide))] using label
  have target : first (slot 1)=true::acc := by simp only [first,Function.update_self,output]
  let moved := moveRegisters slot (List.replicate x true) (true::acc) first
  have he2 := eval_move slot hi (List.replicate x true) (true::acc) first source target
  let out := Function.update moved (slot 1) (false::moved (slot 1))
  have he3 := WordPush.eval_push (slot 1) false moved
  have h23 := sequence_eval (addProgram slot) (WordPush.program (slot 1) false) _ _ _ _ _ he2 he3
  have whole := sequence_eval (WordPush.program (slot 1) true)
    (sequence (addProgram slot) (WordPush.program (slot 1) false)) _ _ _ _ _ he1 h23
  have clear : out (slot 0)=[] := by
    simp [out,moved,moveRegisters,Function.update,hi.eq_iff]
  have result : out (slot 1)=(outputCode (.tip x)).reverse++acc := by
    simp [out,moved,moveRegisters,outputCode,List.reverse_append,List.reverse_replicate,List.append_assoc]
  have frame : ∀ j,(¬∃ i,slot i=j) → out j=r j := by
    intro j hj
    have ne (i : Fin 2) : j≠slot i := by intro h; exact hj ⟨i,h.symm⟩
    simp only [out,moved,moveRegisters,first,Function.update_of_ne (ne 0),Function.update_of_ne (ne 1)]
  have outBound : WordBound S out := by
    intro j
    by_cases h0 : j=slot 0
    · subst j; rw [clear]; simp
    by_cases h1 : j=slot 1
    · subst j
      rw [result,List.length_append,List.length_reverse]
      exact space
    have outside : ¬∃ i,slot i=j := by
      rintro ⟨i,he⟩
      fin_cases i
      · exact h0 he.symm
      · exact h1 he.symm
    rw [frame j outside]
    exact size j
  have run : (program slot).Runs (2+(2*(List.replicate x true).length+2+2+1)+1) r
      (fun out => out (slot 0)=[] ∧ out (slot 1)=(outputCode (.tip x)).reverse++acc ∧ WordBound S out ∧
        ∀ j,(¬∃ i,slot i=j) → out j=r j) := by
    refine ⟨⟨.second (.second true),out⟩,?_,clear,result,outBound,frame⟩
    simpa only [program,WordProgram.sequence,WordConfig.mapState,WordPush.program,out,moved,List.length_replicate] using whole
  have bound : x≤S := by simpa only [label,List.length_replicate] using size (slot 0)
  exact run.mono (by simp only [List.length_replicate]; omega)

end QuartetApprox.MinCut.Word.LeafEmit
