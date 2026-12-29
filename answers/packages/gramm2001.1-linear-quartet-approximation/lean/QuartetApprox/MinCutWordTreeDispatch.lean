module
public import QuartetApprox.MinCutWordTreeLeaf
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeDispatch
open WordProgram
variable {Q : Type}

/-- A fixed two-state instruction consumes one bit of the saved unary n. -/
def dropCount : WordProgram 63 Bool where
  start := false
  code q := if q then .halt else .pop 43 true true true

def choose (fork : WordProgram 63 Q) := branch (WordTest.program (43 : Fin 64))
  (fun q => chooseProgram fork TreeLeaf.program (q == .nonempty))
def program (fork : WordProgram 63 Q) := sequence dropCount (choose fork)

def ForkCorrect (fork : WordProgram 63 Q) (L S T : Nat) : Prop :=
  ∀ parent tail acc r,Forest.Bounded L (parent::tail) → WordBound S r → r 40=parent.wire →
    DepthFirst.Code 50 48 tail acc r → acc.length+Forest.codeSize (parent::tail)≤S → 2≤parent.vertices.length →
    fork.Runs T r (fun out => ∃ after next,Forest.Step parent tail acc after next ∧
      DepthFirst.Code 50 48 after next out ∧ WordBound S out)

theorem eval_drop (n : Nat) (positive : 0<n) (r : RegisterFile 63) (count : r 43=List.replicate n true) :
    dropCount.eval 2 ⟨false,r⟩=some ⟨true,Function.update r (43 : Fin 64) (List.replicate (n-1) true)⟩ := by
  cases n with
  | zero => omega
  | succ n => simp [eval,step,dropCount,count,List.replicate_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem runs_program (fork : WordProgram 63 Q) (L S T : Nat) (correct : ForkCorrect fork L S T)
    (parent : Problem) (tail : List Problem) (acc : List Bool) (r : RegisterFile 63)
    (bounded : Forest.Bounded L (parent::tail)) (decoded : TreeFetch.Post parent tail acc S r)
    (reserve : acc.length+Forest.codeSize (parent::tail)≤S) :
    (program fork).Runs (T+50*(S+1)) r (fun out => ∃ after next,Forest.Step parent tail acc after next ∧
      DepthFirst.Code 50 48 after next out ∧ WordBound S out) := by
  obtain ⟨source,vertices,requests,count,weight,code,size⟩ := decoded
  have valid := bounded.valid parent (by simp)
  have positive := valid.positive parent
  let dropped := Function.update r (43 : Fin 64) (List.replicate (parent.vertices.length-1) true)
  have he1 := eval_drop parent.vertices.length positive r count
  have nBound : parent.vertices.length≤S := by simpa only [count,List.length_replicate] using size 43
  have dropBound : WordBound S dropped := size.update S r 43 _ (by simp only [List.length_replicate]; omega)
  have dropSource : dropped 40=parent.wire := by simpa only [dropped,Function.update_of_ne (show (40 : Fin 64)≠43 by decide)] using source
  have dropVertices : dropped 41=Capacity.verticesWord parent.vertices := by
    simpa only [dropped,Function.update_of_ne (show (41 : Fin 64)≠43 by decide)] using vertices
  have dropCode : DepthFirst.Code 50 48 tail acc dropped := by
    simpa only [DepthFirst.Code,dropped,Function.update_of_ne (show (50 : Fin 64)≠43 by decide),
      Function.update_of_ne (show (48 : Fin 64)≠43 by decide)] using code
  have continuation : (chooseProgram fork TreeLeaf.program (wordStatus (dropped 43) == .nonempty)).Runs
      (T+30*(S+1)) dropped (fun out => ∃ after next,Forest.Step parent tail acc after next ∧
        DepthFirst.Code 50 48 after next out ∧ WordBound S out) := by
    by_cases one : parent.vertices.length=1
    · have empty : dropped 43=[] := by simp [dropped,one]
      have bit : (wordStatus (dropped 43) == WordTestState.nonempty)=false := by rw [empty]; decide
      rw [bit]
      obtain ⟨x,singleton⟩ := List.length_eq_one_iff.mp one
      have run := TreeLeaf.runs_program parent tail acc x singleton dropped S dropBound dropVertices dropCode reserve
      have lifted : TreeLeaf.program.Runs (30*(S+1)) dropped (fun out => ∃ after next,
          Forest.Step parent tail acc after next ∧ DepthFirst.Code 50 48 after next out ∧ WordBound S out) :=
        run.post (fun out hp => by
          exact ⟨tail,(outputCode (.tip x)).reverse++acc,Forest.Step.tip x singleton,hp⟩)
      exact MaxFlow.choose_no _ _ _ _ _ (lifted.mono (by omega))
    · have large : 2≤parent.vertices.length := by omega
      have nonempty : dropped 43≠[] := by
        intro h
        have length := congrArg List.length h
        simp only [dropped,Function.update_self,List.length_replicate,List.length_nil] at length
        omega
      have bit : (wordStatus (dropped 43) == WordTestState.nonempty)=true := by
        rw [wordStatus,ite_eq_right nonempty]
        decide
      rw [bit]
      exact MaxFlow.choose_yes _ _ _ _ _
        ((correct parent tail acc dropped bounded dropBound dropSource dropCode reserve large).mono (by omega))
  obtain ⟨last,he,hp⟩ := continuation
  have test := eval_wordStatus (43 : Fin 64) dropped
  have branchExec := branch_eval (WordTest.program (43 : Fin 64))
    (fun q => chooseProgram fork TreeLeaf.program (q == .nonempty))
    3 ⟨.read,dropped⟩ ⟨wordStatus (dropped 43),dropped⟩ (T+30*(S+1)) last test he
  have branchRun : (choose fork).Runs (T+30*(S+1)+4) dropped (fun out => ∃ after next,
      Forest.Step parent tail acc after next ∧ DepthFirst.Code 50 48 after next out ∧ WordBound S out) := by
    refine ⟨last.mapState (BranchState.second (wordStatus (dropped 43))),?_,hp⟩
    simpa only [choose,WordProgram.branch,WordTest.program,WordConfig.mapState,
      show 3+(T+30*(S+1))+1=T+30*(S+1)+4 by omega] using branchExec
  obtain ⟨final,he2,hq⟩ := branchRun
  have whole := sequence_eval dropCount (choose fork) _ _ _ _ _ he1 he2
  have run : (program fork).Runs (2+(T+30*(S+1)+4)+1) r (fun out => ∃ after next,
      Forest.Step parent tail acc after next ∧ DepthFirst.Code 50 48 after next out ∧ WordBound S out) := by
    refine ⟨final.mapState .second,?_,hq⟩
    simpa only [program,dropCount,WordProgram.sequence,WordConfig.mapState,dropped] using whole
  exact run.mono (by omega)

set_option maxRecDepth 10000 in
theorem program_finite (fork : WordProgram 63 Q) [Fintype Q] : Finite (Control (program fork)) := by infer_instance

end QuartetApprox.MinCut.Word.TreeDispatch
