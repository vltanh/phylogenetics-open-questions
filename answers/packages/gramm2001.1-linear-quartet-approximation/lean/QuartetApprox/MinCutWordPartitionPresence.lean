module
public import QuartetApprox.MinCutWordGate
public import QuartetApprox.MachineWordRangeFold
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionPresence
open WordProgram
variable {K : Nat} {Q R : Type}

def flag : WordTestState → Bool | .nonempty => true | _ => false

def program (i : Fin (K+1)) (yes : WordProgram K Q) (no : WordProgram K R) :=
  branch (WordTest.program i) (fun q => chooseProgram yes no (flag q))

/-- Test literal word nonemptiness without consuming it. In particular a
path consisting only of false bits is correctly recognized as present. -/
theorem program_runs (i : Fin (K+1)) (yes : WordProgram K Q) (no : WordProgram K R)
    (T : Nat) (r : RegisterFile K) (post : RegisterFile K → Prop)
    (hy : r i≠[] → yes.Runs T r post) (hn : r i=[] → no.Runs T r post) :
    (program i yes no).Runs (T+4) r post := by
  have ht := eval_wordStatus i r
  by_cases h : r i=[]
  · obtain ⟨last,he,hp⟩ := hn h
    have hc := chooseProgram_eval_right yes no false T ⟨no.start,r⟩
    rw [he,Option.map_some] at hc
    have hc' : (chooseProgram yes no (flag (wordStatus (r i)))).eval T
        ⟨(chooseProgram yes no (flag (wordStatus (r i)))).start,r⟩=some (last.mapState Sum.inr) := by
      simpa only [wordStatus,h,ite_true,flag,chooseProgram,Bool.false_eq_true,ite_false,WordConfig.mapState] using hc
    have hall := branch_eval (WordTest.program i) (fun q => chooseProgram yes no (flag q)) _ _ _ _ _ ht hc'
    refine ⟨(last.mapState Sum.inr).mapState (.second (wordStatus (r i))),?_,hp⟩
    simpa only [program,WordProgram.branch,WordConfig.mapState,WordTest.program,show (3:Nat)+T+1=T+4 by omega] using hall
  · obtain ⟨last,he,hp⟩ := hy h
    have hc := chooseProgram_eval_left yes no true T ⟨yes.start,r⟩
    rw [he,Option.map_some] at hc
    have hc' : (chooseProgram yes no (flag (wordStatus (r i)))).eval T
        ⟨(chooseProgram yes no (flag (wordStatus (r i)))).start,r⟩=some (last.mapState Sum.inl) := by
      simpa only [wordStatus,h,ite_false,flag,chooseProgram,ite_true,WordConfig.mapState] using hc
    have hall := branch_eval (WordTest.program i) (fun q => chooseProgram yes no (flag q)) _ _ _ _ _ ht hc'
    refine ⟨(last.mapState Sum.inl).mapState (.second (wordStatus (r i))),?_,hp⟩
    simpa only [program,WordProgram.branch,WordConfig.mapState,WordTest.program,show (3:Nat)+T+1=T+4 by omega] using hall

end QuartetApprox.MinCut.Word.PartitionPresence
