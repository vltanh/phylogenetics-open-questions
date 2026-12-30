module
public import QuartetApprox.MinCutWordLocalParseFields
public import QuartetApprox.MinCutWordLocalParsePhase
public import QuartetApprox.MinCutWordCapacityData
@[expose] public section
namespace QuartetApprox.MinCut.Word.LocalParse
open WordProgram

def countProgram := phase Count.program 1 3
def weightProgram := phase DoubleCount.program 0 4
def program := sequence fields (sequence countProgram weightProgram)

/-- Parse the original two-word local input and derive both runtime
parameters by literal counting. The original input and both decoded inner
words are preserved; no n, W or parsed fields are provided to the program. -/
theorem program_runs (vs : List Nat) (qs : List (Request Nat)) (S : Nat) (r : RegisterFile 7)
    (small : WordBound S r) (source : r 0=encodeWords [Capacity.verticesWord vs,Capacity.requestsWord qs]) :
    program.Runs (100*(S+1)) r (fun final => final 0=r 0 ∧ final 1=Capacity.verticesWord vs ∧
      final 2=Capacity.requestsWord qs ∧ final 3=List.replicate vs.length true ∧
      final 4=List.replicate (2*(r 0).length) true ∧ WordBound (2*S) final) := by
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
  obtain ⟨second,hsecond,frameN,hN,b2⟩ := phase_runs Count.program .halt 1 3 (by decide) (by decide)
    (by decide) (by decide) a (List.replicate vs.length true) (2*a.length+2) S S nExec
    (by omega) (by simpa using nSize) (by omega) first.registers b1 h1
  have secondInput : second.registers 0=input := (frameN 0 (by decide) (by decide) (by decide)).trans (h0.trans source)
  have inputSize : input.length≤S := by
    have h := small 0
    rw [source] at h
    exact h
  have wExec : DoubleCount.program.eval (3*input.length+2) ⟨DoubleCount.program.start,![input,[]]⟩=
      some ⟨.halt,![[],List.replicate (2*input.length) true]⟩ := by
    rw [show DoubleCount.program.start=DoubleCount.State.read from rfl]
    simpa only [List.append_nil] using DoubleCount.eval_bits input []
  obtain ⟨last,hlast,frameW,hW,b3⟩ := phase_runs DoubleCount.program .halt 0 4 (by decide) (by decide)
    (by decide) (by decide) input (List.replicate (2*input.length) true) (3*input.length+2) S (2*S) wExec
    (by omega) (by simp; omega) (by omega) second.registers b2 secondInput
  have hlast := sequence_eval countProgram weightProgram _ _ _ _ _ hsecond hlast
  have hall := sequence_eval fields (sequence countProgram weightProgram) _ _ _ _ _ hfirst hlast
  have hr : program.Runs (40*(S+1)+(20*(S+1)+20*(S+1)+1)+1) r (fun final =>
      final 0=r 0 ∧ final 1=Capacity.verticesWord vs ∧ final 2=Capacity.requestsWord qs ∧
      final 3=List.replicate vs.length true ∧ final 4=List.replicate (2*(r 0).length) true ∧ WordBound (2*S) final) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,?_,?_,?_,?_,?_,b3⟩
    · simpa only [program,countProgram,weightProgram,WordProgram.sequence,WordConfig.mapState] using hall
    · exact (frameW 0 (by decide) (by decide) (by decide)).trans ((frameN 0 (by decide) (by decide) (by decide)).trans h0)
    · exact (frameW 1 (by decide) (by decide) (by decide)).trans ((frameN 1 (by decide) (by decide) (by decide)).trans h1)
    · exact (frameW 2 (by decide) (by decide) (by decide)).trans ((frameN 2 (by decide) (by decide) (by decide)).trans h2)
    · exact (frameW 3 (by decide) (by decide) (by decide)).trans hN
    · simpa only [WordConfig.mapState,source] using hW
  exact hr.mono (by omega)

theorem program_runs_saved {K : Nat} (slot : Fin 8 → Fin (K+1)) (hi : Function.Injective slot)
    (vs : List Nat) (qs : List (Request Nat)) (S : Nat) (r : RegisterFile K)
    (small : ∀ i : Fin 8,(r (slot i)).length≤S)
    (source : r (slot 0)=encodeWords [Capacity.verticesWord vs,Capacity.requestsWord qs]) :
    (program.mapRegisters slot).Runs (100*(S+1)) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=Capacity.verticesWord vs ∧ final (slot 2)=Capacity.requestsWord qs ∧
      final (slot 3)=List.replicate vs.length true ∧ final (slot 4)=List.replicate (2*(r (slot 0)).length) true ∧
      (∀ i : Fin 8,(final (slot i)).length≤2*S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 7 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs vs qs S localFile small source
  have hp := eval_mapRegisters program slot hi r (100*(S+1)) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.2.2.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.LocalParse
