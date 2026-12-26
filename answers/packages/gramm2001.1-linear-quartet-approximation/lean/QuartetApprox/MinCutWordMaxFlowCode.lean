module
public import QuartetApprox.MinCutWordMaxFlowPrepare
@[expose] public section
namespace QuartetApprox.MinCut.Word.MaxFlow
open WordProgram

def augmentSlots : Fin 12 → Fin 32 := ![1,3,4,6,7,8,9,10,12,13,15,11]
theorem augmentSlots_injective : Function.Injective augmentSlots := by decide
def augment := AugmentPath.program.mapRegisters augmentSlots
def increase := WordPush.program (25 : Fin 32) true
def augmented := sequence augment increase
def finish := WordPush.program (26 : Fin 32) true
def react := branch (WordTest.program (11 : Fin 32))
  (fun q => chooseProgram augmented finish (q == .nonempty))
def liveProgram := sequence prepare react
def attemptProgram := branch (WordTest.program (26 : Fin 32))
  (fun q => chooseProgram (haltProgram 31) liveProgram (q == .nonempty))

def attemptWrites : Finset (Fin 32) :=
  Finset.univ.filter (fun j => j.val<27 ∧ j≠0 ∧ j≠5 ∧ j≠17 ∧ j≠24)

def Code {n : Nat} (W : Nat) (old : Flow.Runtime (Fin n)) (r : RegisterFile 31) : Prop :=
  r 1=flowArray W old.flow ∧ r 25=List.replicate old.value true ∧ r 14=[] ∧
    match old.stopped with
    | none => r 26=[]
    | some state => r 26=[true] ∧ r 2=stateArray state

theorem Code.update {n : Nat} (W : Nat) (old : Flow.Runtime (Fin n)) (r : RegisterFile 31)
    (i : Fin 32) (word : List Bool) (h1 : i≠1) (h25 : i≠25) (h14 : i≠14)
    (h26 : i≠26) (h2 : i≠2) (code : Code W old r) :
    Code W old (Function.update r i word) := by
  cases old.stopped <;> simpa only [Code,Function.update_of_ne (Ne.symm h1),
    Function.update_of_ne (Ne.symm h25),Function.update_of_ne (Ne.symm h14),
    Function.update_of_ne (Ne.symm h26),Function.update_of_ne (Ne.symm h2)] using code

/-- The following branch lemmas lift executions of concrete finite programs;
no continuation receives an input-dependent program or an execution oracle. -/
theorem choose_yes {K : Nat} {Q R : Type} (A : WordProgram K Q) (B : WordProgram K R)
    (fuel : Nat) (r : RegisterFile K) (post : RegisterFile K → Prop)
    (he : A.Runs fuel r post) : (chooseProgram A B true).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := chooseProgram_eval_left A B true fuel ⟨A.start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState .inl,by simpa only [chooseProgram,ite_true,WordConfig.mapState] using hm,hpost⟩

theorem choose_no {K : Nat} {Q R : Type} (A : WordProgram K Q) (B : WordProgram K R)
    (fuel : Nat) (r : RegisterFile K) (post : RegisterFile K → Prop)
    (he : B.Runs fuel r post) : (chooseProgram A B false).Runs fuel r post := by
  obtain ⟨final,he,hpost⟩ := he
  have hm := chooseProgram_eval_right A B false fuel ⟨B.start,r⟩
  rw [he,Option.map_some] at hm
  exact ⟨final.mapState .inr,by simpa only [chooseProgram,Bool.false_eq_true,ite_false,WordConfig.mapState] using hm,hpost⟩

end QuartetApprox.MinCut.Word.MaxFlow
