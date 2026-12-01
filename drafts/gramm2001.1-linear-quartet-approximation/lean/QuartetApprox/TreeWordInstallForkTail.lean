module
public import QuartetApprox.TreeWordInstallProgram
public import QuartetApprox.TreeWordInstallLists
@[expose] public section
namespace QuartetApprox.TreeWordInstall.FixedProgram
open WordProgram MinCut.Word Fixed

def CoreSaved (file out : RegisterFile 15) : Prop :=
  ∀ j : Fin 16,(j=0 ∨ j=1 ∨ j=2) → out j=file j

/-- The actual fixed installer fork continuation saves the right result,
pops the literal left result, constructs the fork and plugs it into the
actual indexed local tree. The caller's saved source arrays survive. -/
theorem forkTail_runs (trees : List (Tree Nat)) (k : Nat) (hk : k<trees.length)
    (left right : Tree Nat) (rest : List Bool) (file : RegisterFile 15) (S : Nat)
    (size : WordBound S file) (locals : file 2=encodeWords (trees.map outputCode))
    (lower : file 4=outputCode right) (stack : file 14=encodeWord (outputCode left)++rest)
    (forkSpace : (outputCode (.fork left right)).length≤S)
    (plugSpace : (outputCode (plug (.fork left right) (localAt trees k))).length≤S) :
    (forkTail k).Runs (200*(S+1)^2) file (fun out =>
      out 4=outputCode (plug (.fork left right) (localAt trees k)) ∧ WordBound S out ∧
      out 14=rest ∧ CoreSaved file out) := by
  have run : (forkTail k).Runs
      (10*(S+1)+(15*(S+1)+(25*(S+1)+100*(S+1)^2+1)+1)+1) file
      (fun out => out 4=outputCode (plug (.fork left right) (localAt trees k)) ∧ WordBound S out ∧
        out 14=rest ∧ CoreSaved file out) := by
    apply runs_sequence (copyProgram saveSlots) _ (10*(S+1)) (15*(S+1)+(25*(S+1)+100*(S+1)^2+1)+1)
    apply (Copy.runs_program saveSlots saveSlots_injective file S size).post
    intro saved hs
    have savedCore : CoreSaved file saved := by
      intro j hj
      exact hs.2.2.2 j (by rcases hj with rfl|rfl|rfl <;> decide) (by rcases hj with rfl|rfl|rfl <;> decide)
    have savedStack : saved (popSlots 0)=encodeWord (outputCode left)++rest :=
      (hs.2.2.2 14 (by decide) (by decide)).trans stack
    apply runs_sequence (StackRead.program popSlots) _ (15*(S+1)) (25*(S+1)+100*(S+1)^2+1)
    apply (StackRead.runs_program popSlots popSlots_injective (outputCode left) rest saved S hs.2.2.1 savedStack).post
    intro popped hp
    have poppedCore : CoreSaved file popped := by
      intro j hj
      exact (hp.2.2.2.2 j (by rcases hj with rfl|rfl|rfl <;> decide)).trans (savedCore j hj)
    have rightCode : popped 15=outputCode right :=
      (hp.2.2.2.2 15 (by decide)).trans (hs.1.trans lower)
    have leftCode : popped 3=outputCode left := hp.2.1
    apply runs_sequence BuildFork.program (Node.program k) (25*(S+1)) (100*(S+1)^2)
    apply (BuildFork.runs_program (outputCode left) (outputCode right) popped S hp.2.2.2.1 leftCode rightCode forkSpace).post
    intro joined hj
    have joinedCore : CoreSaved file joined := by
      intro j hkeep
      exact (hj.2.2.2.2.2 j (by rcases hkeep with rfl|rfl|rfl <;> decide)
        (by rcases hkeep with rfl|rfl|rfl <;> decide)
        (by rcases hkeep with rfl|rfl|rfl <;> decide)
        (by rcases hkeep with rfl|rfl|rfl <;> decide)).trans (poppedCore j hkeep)
    have joinedStack : joined 14=rest := (hj.2.2.2.2.2 14 (by decide) (by decide) (by decide) (by decide)).trans hp.1
    have joinedLocals : joined 2=encodeWords (trees.map outputCode) := (joinedCore 2 (Or.inr (Or.inr rfl))).trans locals
    apply (Fixed.node_runs trees k hk (.fork left right) joined S hj.2.2.2.2.1 joinedLocals hj.1 plugSpace).post
    intro out ho
    refine ⟨ho.1,ho.2.1,?_,?_⟩
    · exact (ho.2.2 14 (Or.inr (Or.inr (Or.inr rfl)))).trans joinedStack
    · intro j hkeep
      have hn : Node.keep j := by rcases hkeep with rfl|rfl|rfl <;> simp [Node.keep]
      exact (ho.2.2 j hn).trans (joinedCore j hkeep)
  exact run.mono (by nlinarith [Nat.zero_le (S^2)])

end QuartetApprox.TreeWordInstall.FixedProgram
