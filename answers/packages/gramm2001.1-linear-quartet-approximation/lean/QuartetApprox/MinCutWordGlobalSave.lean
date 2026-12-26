module
public import QuartetApprox.MinCutWordMaxFlow
@[expose] public section
namespace QuartetApprox.MinCut.Word.GlobalSave
open WordProgram

def pathSlots : Fin 3 → Fin 6 := ![0,2,5]
def valueSlots : Fin 3 → Fin 6 := ![1,3,5]
theorem pathSlots_injective : Function.Injective pathSlots := by decide
theorem valueSlots_injective : Function.Injective valueSlots := by decide
def pathCopy := copyProgram pathSlots
def valueCopy := copyProgram valueSlots
def flagClear := clearProgram (4 : Fin 6)
def flagPush := WordPush.program (4 : Fin 6) true
def program := sequence pathCopy (sequence valueCopy (sequence flagClear flagPush))

theorem program_runs (r : RegisterFile 5) (S : Nat) (size : WordBound S r) (positive : 1≤S) :
    program.Runs (30*(S+1)) r (fun out => out 0=r 0 ∧ out 1=r 1 ∧
      out 2=r 0 ∧ out 3=r 1 ∧ out 4=[true] ∧ WordBound S out) := by
  let first := copyRegisters pathSlots r
  let second := copyRegisters valueSlots first
  let cleared := Function.update second (4 : Fin 6) []
  let out := Function.update cleared (4 : Fin 6) [true]
  have he1 := copyProgram_eval pathSlots pathSlots_injective r
  have he2 := copyProgram_eval valueSlots valueSlots_injective first
  have he3 := eval_clearProgram (4 : Fin 6) second
  have he4 := WordPush.eval_push (4 : Fin 6) true cleared
  have h34 := sequence_eval flagClear flagPush _ _ _ _ _ he3 he4
  have h234 := sequence_eval valueCopy (sequence flagClear flagPush) _ _ _ _ _ he2 h34
  have hall := sequence_eval pathCopy (sequence valueCopy (sequence flagClear flagPush)) _ _ _ _ _ he1 h234
  have firstBound := AugmentMatrix.copy_bound pathSlots r S size
  have secondBound := AugmentMatrix.copy_bound valueSlots first S firstBound
  have outBound : WordBound S out := (secondBound.update S second 4 [] (by simp)).update S cleared 4 [true]
    (by simpa using positive)
  let budget := (r (pathSlots 1)).length+(r (pathSlots 2)).length+7*(r (pathSlots 0)).length+10+
    ((first (valueSlots 1)).length+(first (valueSlots 2)).length+7*(first (valueSlots 0)).length+10+
      ((second 4).length+2+2+1)+1)+1
  have run : program.Runs budget r (fun out => out 0=r 0 ∧ out 1=r 1 ∧
      out 2=r 0 ∧ out 3=r 1 ∧ out 4=[true] ∧ WordBound S out) := by
    refine ⟨⟨.second (.second (.second true)),out⟩,?_,?_,?_,?_,?_,?_,outBound⟩
    · simpa only [program,pathCopy,valueCopy,flagClear,flagPush,budget,WordProgram.sequence,WordConfig.mapState,
        out,cleared,Function.update_self] using hall
    all_goals simp [out,cleared,first,second,copyRegisters,pathSlots,valueSlots,Function.update]
  apply run.mono
  have h1 := size (pathSlots 1)
  have h2 := size (pathSlots 2)
  have h0 := size (pathSlots 0)
  have h3 : (first (valueSlots 1)).length≤S := firstBound (valueSlots 1)
  have h4 : (first (valueSlots 2)).length≤S := firstBound (valueSlots 2)
  have h5 : (first (valueSlots 0)).length≤S := firstBound (valueSlots 0)
  have h6 : (second 4).length≤S := secondBound 4
  dsimp only [budget]
  omega

theorem program_runs_saved {K : Nat} (slot : Fin 6 → Fin (K+1)) (hi : Function.Injective slot)
    (r : RegisterFile K) (S : Nat) (size : WordBound S r) (positive : 1≤S) :
    (program.mapRegisters slot).Runs (30*(S+1)) r (fun out =>
      out (slot 0)=r (slot 0) ∧ out (slot 1)=r (slot 1) ∧ out (slot 2)=r (slot 0) ∧
      out (slot 3)=r (slot 1) ∧ out (slot 4)=[true] ∧ WordBound S out ∧
      ∀ j,(¬∃ i,slot i=j) → out j=r j) := by
  let localFile : RegisterFile 5 := fun i => r (slot i)
  obtain ⟨last,he,hp⟩ := program_runs localFile S (fun i => size _) positive
  have hm := eval_mapRegisters program slot hi r (30*(S+1)) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hm
  have hin : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨last.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hin] using hm
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hp.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hp.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hp.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hp.2.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.2.1
  · intro j
    by_cases hj : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := hj
      simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.2.2 i
    · simpa only [WordConfig.mapRegisters,Function.extend_apply' _ _ _ hj] using size j
  · intro j hj
    exact Function.extend_apply' _ _ _ hj

end QuartetApprox.MinCut.Word.GlobalSave
