module
public import QuartetApprox.TreeWordInstallCoreTrace
@[expose] public section
namespace QuartetApprox.TreeWordInstall.Core
open WordProgram

set_option maxHeartbeats 3000000 in
theorem runs_program (below t : Tree Nat) (acc : List Bool) (file : RegisterFile 4) (S : Nat)
    (size : WordBound S file) (input : file 0=outputCode t) (lower : file 1=outputCode below)
    (output : file 2=acc) (space : (outputCode (plug below t)).length+acc.length≤S) :
    program.Runs (25*(S+1)^2) file (Post below t [] acc S) := by
  obtain ⟨last,cost,costBound,post,bridge⟩ := trace below t [] acc file S size
    (by simpa only [List.append_nil] using input) lower output space
  have whole := (bridge 2).trans (eval_empty last post.1)
  have run : program.Runs (cost+2) file (Post below t [] acc S) := ⟨⟨.halt,last⟩,whole,post⟩
  have inputLength : (outputCode t).length≤S := by simpa only [input] using size 0
  have clockBound := costBound.trans ((clock_bound S t).trans (Nat.mul_le_mul_left (20*(S+1)) inputLength))
  exact run.mono (by nlinarith)

end QuartetApprox.TreeWordInstall.Core
