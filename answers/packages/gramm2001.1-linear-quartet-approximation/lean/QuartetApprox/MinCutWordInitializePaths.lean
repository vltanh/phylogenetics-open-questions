module
public import QuartetApprox.MinCutWordInitializeData
public import QuartetApprox.MachineWordBits
@[expose] public section
namespace QuartetApprox.MinCut.Word.InitializePaths
open WordProgram

def repeatSlots : Fin 7 → Fin 7 := ![2,0,1,3,4,5,6]
theorem repeatSlots_injective : Function.Injective repeatSlots := by decide
def repeated := InitializeRepeat.program.mapRegisters repeatSlots
def suffix := sequence (WordPush.program (1 : Fin 7) false) (WordPush.program (1 : Fin 7) true)

/-- A literal n-iteration empty-word loop builds n false bits. Two pushes
then construct exactly the path-array code for source position zero. -/
def program := sequence (clearProgram (2 : Fin 7)) (sequence repeated suffix)

theorem program_runs (n W S : Nat) (positive : 0<n) (storage : storageBound n W≤S)
    (r : RegisterFile 6) (small : WordBound S r) (count : r 0=List.replicate n true) :
    program.Runs (50*(S+1)^2) r (fun final => final 0=r 0 ∧
      final 1=stateArray (Flow.initial (⟨0,positive⟩ : Fin n)) ∧ WordBound S final) := by
  let cleared := Function.update r (2 : Fin 7) []
  have hclear := eval_clearProgram (2 : Fin 7) r
  have b0 : WordBound S cleared := WordBound.update S r small 2 [] (by simp)
  have hn : n≤S := (storageBound_basics n W).1.trans storage
  obtain ⟨first,hfirst,hp⟩ := InitializeRepeat.program_runs_saved repeatSlots repeatSlots_injective n S [] cleared
    (fun i => b0 (repeatSlots i)) (Function.update_self _ _ _) (by simpa [cleared,repeatSlots] using count)
    (by simpa only [Initialize.empty_words,List.length_replicate] using hn)
  have b1 := InitializeRepeat.framed_bound repeatSlots cleared first.registers S b0 hp.2.2.2.1 hp.2.2.2.2
  have hword : first.registers 1=List.replicate n false := hp.2.2.1.trans (Initialize.empty_words n)
  let pushedFalse := Function.update first.registers (1 : Fin 7) (false::first.registers 1)
  let pushedTrue := Function.update pushedFalse (1 : Fin 7) (true::pushedFalse 1)
  have hf := WordPush.eval_push (1 : Fin 7) false first.registers
  have ht := WordPush.eval_push (1 : Fin 7) true pushedFalse
  have hs := sequence_eval (WordPush.program (1 : Fin 7) false) (WordPush.program (1 : Fin 7) true) _ _ _ _ _ hf ht
  have hlast := sequence_eval repeated suffix _ _ _ _ _ hfirst hs
  have hall := sequence_eval (clearProgram (2 : Fin 7)) (sequence repeated suffix) _ _ _ _ _ hclear hlast
  have size := Initialize.initial_size n W S positive storage
  have bf : WordBound S pushedFalse := b1.update _ _ _ _ (by simp [hword]; omega)
  have bt : WordBound S pushedTrue := bf.update _ _ _ _ (by simp [pushedFalse,hword]; omega)
  have hr : program.Runs ((r 2).length+2+(40*(S+1)^2+(2+2+1)+1)+1) r
      (fun final => final 0=r 0 ∧ final 1=stateArray (Flow.initial (⟨0,positive⟩ : Fin n)) ∧ WordBound S final) := by
    refine ⟨⟨.second (.second (.second true)),pushedTrue⟩,?_,?_,?_,bt⟩
    · simpa only [program,suffix,WordProgram.sequence,WordConfig.mapState,clearProgram,WordPush.program] using hall
    · simpa [pushedTrue,pushedFalse,Function.update,cleared,repeatSlots] using hp.2.1
    · rw [Initialize.initial_code]
      simp [pushedTrue,pushedFalse,hword,List.replicate_succ]
  exact hr.mono (by have h2 := small 2; nlinarith)

theorem program_runs_saved {K : Nat} (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (n W S : Nat) (positive : 0<n) (storage : storageBound n W≤S) (r : RegisterFile K)
    (small : ∀ i : Fin 7,(r (slot i)).length≤S) (count : r (slot 0)=List.replicate n true) :
    (program.mapRegisters slot).Runs (50*(S+1)^2) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=stateArray (Flow.initial (⟨0,positive⟩ : Fin n)) ∧
      (∀ i : Fin 7,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 6 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs n W S positive storage localFile small count
  have hp := eval_mapRegisters program slot hi r (50*(S+1)^2) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.InitializePaths
