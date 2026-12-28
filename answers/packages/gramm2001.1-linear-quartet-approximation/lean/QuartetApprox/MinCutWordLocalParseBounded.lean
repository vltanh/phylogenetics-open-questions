module
public import QuartetApprox.MinCutWordLocalParse
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalParse
open WordProgram

theorem phase_runs_clean {Q : Type} (P : WordProgram 1 Q) (terminal : Q) (source counter : Fin 8)
    (copyInjective : Function.Injective (phaseCopy source)) (coreInjective : Function.Injective (phaseCore counter))
    (counter5 : counter≠5) (counter7 : counter≠7) (input out : List Bool) (fuel S B : Nat)
    (exec : P.eval fuel ⟨P.start,![input,[]]⟩=some ⟨terminal,![[],out]⟩)
    (clock : fuel≤3*(S+1)) (size : out.length≤B) (enough : S≤B)
    (r : RegisterFile 7) (small : WordBound S r) (saved : r source=input) :
    (phase P source counter).Runs (20*(S+1)) r (fun final =>
      (∀ j,j≠counter → j≠5 → j≠7 → final j=r j) ∧ final counter=out ∧ final 5=[] ∧ final 7=[] ∧ WordBound B final) := by
  let copied := copyRegisters (phaseCopy source) r
  let cleared := Function.update copied counter []
  have hcopy := copyProgram_eval (phaseCopy source) copyInjective r
  have hclear := eval_clearProgram counter copied
  have b1 := AugmentMatrix.copy_bound (phaseCopy source) r S small
  have b2 : WordBound S cleared := WordBound.update S copied b1 counter [] (by simp)
  have bB : WordBound B cleared := fun j => (b2 j).trans enough
  have sourceWord : cleared (phaseCore counter 0)=input := by
    simp only [phaseCore,Matrix.cons_val,cleared,Function.update_of_ne counter5.symm]
    exact (copyRegisters_target (phaseCopy source) r).trans saved
  obtain ⟨last,hlast,hp⟩ := counter_saved P terminal (phaseCore counter) coreInjective input out fuel B exec
    cleared sourceWord (Function.update_self _ _ _) bB size
  have clear7 : cleared 7=[] := (Function.update_of_ne counter7.symm _ _).trans
    (copyRegisters_work (phaseCopy source) copyInjective r)
  have last7 : last.registers 7=[] := (hp.2.2.1 7 (by simp [phaseCore]) counter7.symm).trans clear7
  have hlast := sequence_eval (clearProgram counter) (P.mapRegisters (phaseCore counter)) _ _ _ _ _ hclear hlast
  have hall := sequence_eval (copyProgram (phaseCopy source)) _ _ _ _ _ _ hcopy hlast
  have hr : (phase P source counter).Runs
      ((r 5).length+(r 7).length+7*(r source).length+10+((copied counter).length+2+fuel+1)+1) r
      (fun final => (∀ j,j≠counter → j≠5 → j≠7 → final j=r j) ∧ final counter=out ∧ final 5=[] ∧ final 7=[] ∧ WordBound B final) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,?_,hp.2.1,hp.1,last7,hp.2.2.2⟩
    · simpa only [phase,phaseCopy,Matrix.cons_val,WordProgram.sequence,WordConfig.mapState] using hall
    · intro j hc h5 h7
      exact (hp.2.2.1 j h5 hc).trans ((Function.update_of_ne hc _ _).trans (copyRegisters_frame (phaseCopy source) r j h5 h7))
  apply hr.mono
  have h5 := small 5
  have h7 := small 7
  have hs := small source
  have hc : (copied counter).length≤S := b1 counter
  omega

/-- The same parser preserves a fixed caller storage budget when that
budget covers its actual unary W output. All three private words are empty. -/
theorem program_runs_bounded (vs : List Nat) (qs : List (Request Nat)) (S : Nat) (r : RegisterFile 7)
    (small : WordBound S r) (source : r 0=encodeWords [Capacity.verticesWord vs,Capacity.requestsWord qs])
    (headroom : 2*(r 0).length≤S) :
    program.Runs (100*(S+1)) r (fun final => final 0=r 0 ∧ final 1=Capacity.verticesWord vs ∧
      final 2=Capacity.requestsWord qs ∧ final 3=List.replicate vs.length true ∧
      final 4=List.replicate (2*(r 0).length) true ∧ final 5=[] ∧ final 6=[] ∧ final 7=[] ∧ WordBound S final) := by
  let a := Capacity.verticesWord vs
  let b := Capacity.requestsWord qs
  let input := encodeWords [a,b]
  obtain ⟨first,hfirst,h0,h1,h2,h3,h4,h5,h6,h7,b1⟩ := fields_runs a b S r small source
  have aSize : a.length≤S := by rw [← h1]; exact b1 1
  have nSize : vs.length≤S := by
    have h := encodeWords_length_ge (vs.map (fun x => List.replicate x true))
    have h' : vs.length≤a.length := by simpa only [a,Capacity.verticesWord,List.length_map] using h
    exact h'.trans aSize
  have nExec : Count.program.eval (2*a.length+2) ⟨Count.program.start,![a,[]]⟩=
      some ⟨.halt,![[],List.replicate vs.length true]⟩ := by
    rw [show Count.program.start=Count.State.read from rfl]
    simpa only [a,Capacity.verticesWord,List.length_map] using Count.eval_words_linear (vs.map (fun x => List.replicate x true))
  obtain ⟨second,hsecond,frameN,hN,n5,n7,b2⟩ := phase_runs_clean Count.program .halt 1 3 (by decide) (by decide)
    (by decide) (by decide) a (List.replicate vs.length true) (2*a.length+2) S S nExec
    (by omega) (by simpa using nSize) (by omega) first.registers b1 h1
  have secondInput : second.registers 0=input := (frameN 0 (by decide) (by decide) (by decide)).trans (h0.trans source)
  have inputSize : input.length≤S := by have h := small 0; rw [source] at h; exact h
  have outputSize : 2*input.length≤S := by have h := headroom; rw [source] at h; exact h
  have wExec : DoubleCount.program.eval (3*input.length+2) ⟨DoubleCount.program.start,![input,[]]⟩=
      some ⟨.halt,![[],List.replicate (2*input.length) true]⟩ := by
    rw [show DoubleCount.program.start=DoubleCount.State.read from rfl]
    simpa only [List.append_nil] using DoubleCount.eval_bits input []
  obtain ⟨last,hlast,frameW,hW,w5,w7,b3⟩ := phase_runs_clean DoubleCount.program .halt 0 4 (by decide) (by decide)
    (by decide) (by decide) input (List.replicate (2*input.length) true) (3*input.length+2) S S wExec
    (by omega) (by simpa using outputSize) (by omega) second.registers b2 secondInput
  have hlast := sequence_eval countProgram weightProgram _ _ _ _ _ hsecond hlast
  have hall := sequence_eval fields (sequence countProgram weightProgram) _ _ _ _ _ hfirst hlast
  have hr : program.Runs (40*(S+1)+(20*(S+1)+20*(S+1)+1)+1) r (fun final => final 0=r 0 ∧
      final 1=Capacity.verticesWord vs ∧ final 2=Capacity.requestsWord qs ∧ final 3=List.replicate vs.length true ∧
      final 4=List.replicate (2*(r 0).length) true ∧ final 5=[] ∧ final 6=[] ∧ final 7=[] ∧ WordBound S final) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,?_,?_,?_,?_,?_,w5,?_,w7,b3⟩
    · simpa only [program,countProgram,weightProgram,WordProgram.sequence,WordConfig.mapState] using hall
    · exact (frameW 0 (by decide) (by decide) (by decide)).trans ((frameN 0 (by decide) (by decide) (by decide)).trans h0)
    · exact (frameW 1 (by decide) (by decide) (by decide)).trans ((frameN 1 (by decide) (by decide) (by decide)).trans h1)
    · exact (frameW 2 (by decide) (by decide) (by decide)).trans ((frameN 2 (by decide) (by decide) (by decide)).trans h2)
    · exact (frameW 3 (by decide) (by decide) (by decide)).trans hN
    · simpa only [WordConfig.mapState,source] using hW
    · exact (frameW 6 (by decide) (by decide) (by decide)).trans ((frameN 6 (by decide) (by decide) (by decide)).trans h6)
  exact hr.mono (by omega)

theorem program_runs_saved_bounded {K : Nat} (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (qs : List (Request Nat)) (S : Nat) (r : RegisterFile K)
    (small : ∀ i : Fin 8,(r (slot i)).length≤S)
    (source : r (slot 0)=encodeWords [Capacity.verticesWord vs,Capacity.requestsWord qs])
    (headroom : 2*(r (slot 0)).length≤S) :
    (program.mapRegisters slot).Runs (100*(S+1)) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=Capacity.verticesWord vs ∧ final (slot 2)=Capacity.requestsWord qs ∧
      final (slot 3)=List.replicate vs.length true ∧ final (slot 4)=List.replicate (2*(r (slot 0)).length) true ∧
      final (slot 5)=[] ∧ final (slot 6)=[] ∧ final (slot 7)=[] ∧
      (∀ i : Fin 8,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 7 := fun i => r (slot i)
  obtain ⟨final,he,h0,h1,h2,h3,h4,h5,h6,h7,bound⟩ := program_runs_bounded vs qs S localFile small source headroom
  have hp := eval_mapRegisters program slot hi r (100*(S+1)) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using h0
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using h1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using h2
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using h3
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using h4
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using h5
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using h6
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using h7
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using bound i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

end QuartetApprox.MinCut.Word.LocalParse
