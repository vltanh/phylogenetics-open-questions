module
public import QuartetApprox.TreeWordInstallCoreSteps
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Core
open WordProgram

def Post (below t : Tree Nat) (tail acc : List Bool) (S : Nat) (file : RegisterFile 4) : Prop :=
  file 0=tail ∧ file 1=outputCode below ∧ file 2=(outputCode (plug below t)).reverse++acc ∧ WordBound S file

theorem advance_bound (tail acc : List Bool) (file : RegisterFile 4) (S : Nat) (size : WordBound S file)
    (tailBound : tail.length≤S) (accBound : acc.length≤S) : WordBound S (advance tail acc file) :=
  (size.update S file 0 tail tailBound).update S _ 2 acc accBound

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem trace (below t : Tree Nat) (tail acc : List Bool) (file : RegisterFile 4) (S : Nat)
    (size : WordBound S file) (input : file 0=outputCode t++tail) (lower : file 1=outputCode below)
    (output : file 2=acc) (space : (outputCode (plug below t)).length+acc.length≤S) :
    ∃ final cost,cost≤clock S t ∧ Post below t tail acc S final ∧
      ∀ future,program.eval (cost+future) ⟨.outer,file⟩=program.eval future ⟨.outer,final⟩ := by
  induction t generalizing tail acc file with
  | tip x =>
    have tailBound : tail.length≤S := by
      have h := size 0
      rw [input,List.length_append] at h
      omega
    cases x with
    | zero =>
      let start := Function.update file (0 : Fin 5) tail
      have startBound := size.update S file 0 tail tailBound
      have startBelow : start 1=outputCode below := by simpa only [start,Function.update_of_ne (show (1 : Fin 5)≠0 by decide)] using lower
      have startAcc : start 2=acc := by simpa only [start,Function.update_of_ne (show (2 : Fin 5)≠0 by decide)] using output
      obtain ⟨last,exec,h0,h1,h2,h3,h4,lastBound⟩ := Marker.runs_program (outputCode below) acc start S startBound startBelow startAcc space
      obtain ⟨cost,costBound,bridge⟩ := marker_call (15*(S+1)) start last exec
      refine ⟨last.registers,cost+2,?_,?_,?_⟩
      · simp only [clock]
        omega
      · refine ⟨?_,h1,h2,lastBound⟩
        exact h0.trans (Function.update_self _ _ _)
      · intro future
        rw [show cost+2+future=(cost+future)+2 by omega,marker_prefix tail file input]
        exact bridge future
    | succ x =>
      let head := advance (List.replicate x true++false::tail) (true::acc) file
      let final := positiveResult x tail (true::acc) head
      have headInput : head 0=List.replicate x true++false::tail := by simp [head,advance]
      have headOutput : head 2=true::acc := by simp [head,advance]
      have finalEq : final=advance tail ((outputCode (.tip x)).reverse++acc) file := by
        funext i
        fin_cases i <;> simp [final,positiveResult,head,advance,Function.update,outputCode,
          List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc]
      have finalBound : WordBound S final := by
        rw [finalEq]
        exact advance_bound _ _ file S size tailBound (by simpa only [List.length_append,List.length_reverse,plug] using space)
      refine ⟨final,2*x+5,le_rfl,?_,?_⟩
      · rw [finalEq]
        refine ⟨?_,?_,?_,by simpa only [finalEq] using finalBound⟩
        · simp [advance]
        · simpa only [advance,Function.update_of_ne (show (1 : Fin 5)≠2 by decide),
            Function.update_of_ne (show (1 : Fin 5)≠0 by decide)] using lower
        · simp [advance,plug]
      · intro future
        rw [show 2*x+5+future=(2*x+2+future)+3 by omega,positive_prefix x tail acc file input output]
        exact positive_walk x tail (true::acc) head headInput headOutput future
  | fork l r ihl ihr =>
    have wholeSpace : 1+(outputCode (plug below l)).length+(outputCode (plug below r)).length+acc.length≤S := by
      have h := space
      simp only [plug,outputCode,List.length_cons,List.length_append] at h
      omega
    let first := advance (outputCode l++outputCode r++tail) (false::acc) file
    have firstTail : (outputCode l++outputCode r++tail).length≤S := by
      have h := size 0
      rw [input] at h
      simp only [outputCode,List.length_append,List.length_cons] at h ⊢
      omega
    have firstBound : WordBound S first := advance_bound _ _ file S size firstTail (by simp only [List.length_cons]; omega)
    have firstInput : first 0=outputCode l++(outputCode r++tail) := by simp [first,advance,List.append_assoc]
    have firstBelow : first 1=outputCode below := by
      simpa only [first,advance,Function.update_of_ne (show (1 : Fin 5)≠2 by decide),
        Function.update_of_ne (show (1 : Fin 5)≠0 by decide)] using lower
    have firstAcc : first 2=false::acc := by simp [first,advance]
    have leftSpace : (outputCode (plug below l)).length+(false::acc).length≤S := by simp only [List.length_cons]; omega
    obtain ⟨middle,leftCost,leftBound,leftPost,leftBridge⟩ := ihl (outputCode r++tail) (false::acc) first
      firstBound firstInput firstBelow firstAcc leftSpace
    let middleAcc := (outputCode (plug below l)).reverse++false::acc
    have rightSpace : (outputCode (plug below r)).length+middleAcc.length≤S := by
      simp only [middleAcc,List.length_append,List.length_reverse,List.length_cons]
      omega
    obtain ⟨last,rightCost,rightBound,rightPost,rightBridge⟩ := ihr tail middleAcc middle
      leftPost.2.2.2 leftPost.1 leftPost.2.1 leftPost.2.2.1 rightSpace
    refine ⟨last,2+leftCost+rightCost,?_,?_,?_⟩
    · simp only [clock]
      omega
    · refine ⟨rightPost.1,rightPost.2.1,?_,rightPost.2.2.2⟩
      rw [rightPost.2.2.1]
      simp [middleAcc,plug,outputCode,List.reverse_cons,List.reverse_append,List.append_assoc]
    · intro future
      rw [show 2+leftCost+rightCost+future=(leftCost+(rightCost+future))+2 by omega,fork_prefix l r tail acc file input output]
      exact (leftBridge (rightCost+future)).trans (rightBridge future)

end QuartetApprox.TreeWordInstall.Core
