module
public import QuartetApprox.MinCutWordTreeDispatch
@[expose] public section
namespace QuartetApprox.MinCut.Word.TreeBody
open WordProgram
variable {Q : Type}

def program (fork : WordProgram 63 Q) := sequence TreeFetch.program (TreeDispatch.program fork)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem correct (fork : WordProgram 63 Q) (L S T : Nat) (correctFork : TreeDispatch.ForkCorrect fork L S T) :
    DepthFirst.BodyCorrect (program fork) 50 48 L S (T+200*(S+1)) := by
  intro parent tail acc r bounded size code reserve
  have fetched := TreeFetch.runs_program parent tail acc r S size code
  have run := runs_sequence TreeFetch.program (TreeDispatch.program fork) (120*(S+1)) (T+50*(S+1)) r
    (fun out => ∃ after next,Forest.Step parent tail acc after next ∧
      DepthFirst.Code 50 48 after next out ∧ WordBound S out)
    (fetched.post (fun current decoded => TreeDispatch.runs_program fork L S T correctFork parent tail acc current bounded decoded reserve))
  exact run.mono (by omega)

set_option maxRecDepth 10000 in
theorem program_finite (fork : WordProgram 63 Q) [Fintype Q] : Finite (Control (program fork)) := by infer_instance

end QuartetApprox.MinCut.Word.TreeBody
