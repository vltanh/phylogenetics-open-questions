module
public import QuartetApprox.MinCutWordGlobalLoop
@[expose] public section
namespace QuartetApprox.MinCut.Word.Global
open WordProgram

def clearBest := clearProgram (34 : Fin 40)
def program := sequence clearBest loopProgram
def writes : Finset (Fin 40) := insert 34 loopWrites

def MinimumCode {n : Nat} (c : Flow.Capacity (Fin n)) (s : Fin n) (out : RegisterFile 39) : Prop :=
  ∃ p : Pick n,BestWords (some p) out ∧ Good c s n p ∧
    ∀ B : Finset (Fin n),B.Nonempty → Bᶜ.Nonempty →
      Flow.cutCapacity c (Flow.seen p.state)≤Flow.cutCapacity c B

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- The actual fixed-source/all-terminals program returns an encoded
nontrivial global minimum cut of the actual undirected capacity matrix. -/
theorem runs_program {n : Nat} (large : 2≤n) (c : Flow.Capacity (Fin n)) (W S : Nat)
    (symmetric : ∀ x y,c x y=c y x) (capacityBound : ∀ x y,c x y≤W)
    (sourceBound : ∑ y,c ⟨0,by omega⟩ y≤W) (r : RegisterFile 39)
    (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hW : r 5=List.replicate W true) (hn : r 17=List.replicate n true) :
    program.Runs (6500*(S+1)^6) r (fun out => StreamFrame writes out r ∧ WordBound S out ∧
      MinimumCode c ⟨0,by omega⟩ out) := by
  have positive : 0<n := by omega
  let s : Fin n := ⟨0,positive⟩
  let cleared := Function.update r (34 : Fin 40) []
  have he1 := eval_clearProgram (34 : Fin 40) r
  have clearBound : WordBound S cleared := size.update S r 34 [] (by simp)
  have clearCap : cleared 0=capacityArray c := by simpa only [cleared,Function.update_of_ne (show (0 : Fin 40)≠34 by decide)] using hcap
  have clearW : cleared 5=List.replicate W true := by simpa only [cleared,Function.update_of_ne (show (5 : Fin 40)≠34 by decide)] using hW
  have clearN : cleared 17=List.replicate n true := by simpa only [cleared,Function.update_of_ne (show (17 : Fin 40)≠34 by decide)] using hn
  have initial : Progress c s 0 cleared := ⟨none,by change 0≤1; omega,Function.update_self _ _ _⟩
  obtain ⟨last,he2,hp⟩ := runs_loop positive c W S capacityBound sourceBound cleared clearBound big clearCap clearW clearN initial
  obtain ⟨best,good,words⟩ := hp.2.2
  have minimum : MinimumCode c s last.registers := by
    cases best with
    | none => have impossible : n≤1 := good; omega
    | some p => exact ⟨p,words,good.2,(good.2.global_minimum positive c symmetric p).2.2⟩
  have whole := sequence_eval clearBest loopProgram _ _ _ _ _ he1 he2
  have run : program.Runs ((r 34).length+2+6000*(S+1)^6+1) r
      (fun out => StreamFrame writes out r ∧ WordBound S out ∧ MinimumCode c s out) := by
    refine ⟨last.mapState .second,?_,?_,hp.2.1,minimum⟩
    · simpa only [program,clearBest,clearProgram,WordProgram.sequence,WordConfig.mapState] using whole
    · intro j hj
      have outside : j≠34 ∧ j∉loopWrites := by simpa only [writes,Finset.mem_insert,not_or] using hj
      exact (hp.1 j outside.2).trans (Function.update_of_ne outside.1 _ _)
  have base : S+1≤(S+1)^6 := by
    have one : 1≤(S+1)^5 := Nat.one_le_pow 5 (S+1) (by omega)
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) one
  have h34 := size 34
  exact run.mono (by omega)

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 10000 in
set_option maxHeartbeats 3000000 in
theorem program_finite : Finite (Control program) := by
  letI : Fintype (Control MaxFlow.program) := MaxFlow.programFintype
  letI : Fintype (Control bodyProgram) := by infer_instance
  change Finite (SequenceState Bool (Control loopProgram))
  infer_instance

end QuartetApprox.MinCut.Word.Global
