module
public import QuartetApprox.MachineAnchorSetup
public import QuartetApprox.MinCutWordAdd
@[expose] public section
namespace QuartetApprox.AnchorInputMachine
open WordProgram

def finishMoved (tags : List Bool) (r : Registers) :=
  MinCut.Word.moveRegisters (![3,0] : Fin 2 → Fin 20) tags.reverse [] r
def finishCopied (tags : List Bool) (r : Registers) := copyRegisters (![1,19,18] : Fin 3 → Fin 20) (finishMoved tags r)
def finishDropped (tags : List Bool) (r : Registers) :=
  Function.update (finishCopied tags r) 19 ((finishCopied tags r) 19).tail
def finishPrefixed (tags : List Bool) (r : Registers) :=
  Function.update (finishDropped tags r) 0 (false::finishDropped tags r 0)
def finishOutput (n : Nat) (tags : List Bool) (r : Registers) :=
  MinCut.Word.moveRegisters (![19,0] : Fin 2 → Fin 20) (List.replicate (n-1) true) (false::tags) (finishPrefixed tags r)
def finishClock (n : Nat) (tags : List Bool) (r : Registers) :=
  2*tags.length+(r 19).length+(r 18).length+7*n+2*(n-1)+22

theorem finish_eval (n : Nat) (tags : List Bool) (r : Registers)
    (h0 : r 0=[]) (hn : r 1=List.replicate n true) (h3 : r 3=tags.reverse) :
    finish.eval (finishClock n tags r) ⟨finish.start,r⟩=
      some ⟨.second (.second (.second (.second .halt))),finishOutput n tags r⟩ := by
  let rA := finishMoved tags r
  let rB := finishCopied tags r
  let rC := finishDropped tags r
  let rD := finishPrefixed tags r
  have hmove0 := MinCut.Word.eval_move (![3,0] : Fin 2 → Fin 20) (by decide) tags.reverse [] r h3 h0
  have hmove : (WordMove.program.mapRegisters (![3,0] : Fin 2 → Fin 20)).eval
      (2*tags.length+2) ⟨.read,r⟩=some ⟨.halt,rA⟩ := by
    simpa only [List.length_reverse,MinCut.Word.addProgram,rA,finishMoved] using hmove0
  have hA0 : rA 0=tags := by simp [rA,finishMoved,MinCut.Word.moveRegisters]
  have hA1 : rA 1=List.replicate n true := by simpa [rA,finishMoved,MinCut.Word.moveRegisters] using hn
  have hA19 : rA 19=r 19 := by simp [rA,finishMoved,MinCut.Word.moveRegisters]
  have hA18 : rA 18=r 18 := by simp [rA,finishMoved,MinCut.Word.moveRegisters]
  have hcopy0 := copyProgram_eval (![1,19,18] : Fin 3 → Fin 20) (by decide) rA
  have hcopy : (copyProgram (![1,19,18] : Fin 3 → Fin 20)).eval
      ((r 19).length+(r 18).length+7*n+10) ⟨(copyProgram (![1,19,18] : Fin 3 → Fin 20)).start,rA⟩=
      some ⟨.second (.second .halt),rB⟩ := by
    simpa [hA1,hA19,hA18,rB,finishCopied] using hcopy0
  have hB19 : rB 19=List.replicate n true := by simp [rB,finishCopied,copyRegisters,finishMoved,MinCut.Word.moveRegisters,hn]
  have hB0 : rB 0=tags := by simpa [rB,finishCopied,copyRegisters] using hA0
  have hdrop := WordDrop.eval_drop (19 : Fin 20) rB
  have hdrop' : (WordDrop.program (19 : Fin 20)).eval 2 ⟨false,rB⟩=some ⟨true,rC⟩ := hdrop
  have htail : (List.replicate n true).tail=List.replicate (n-1) true := by cases n <;> simp [List.replicate_succ]
  have hC19 : rC 19=List.replicate (n-1) true := by simp [rC,finishDropped,finishCopied,copyRegisters,finishMoved,MinCut.Word.moveRegisters,hn,htail]
  have hC0 : rC 0=tags := by simpa [rC,finishDropped] using hB0
  have hpush : (WordPush.program (0 : Fin 20) false).eval 2 ⟨false,rC⟩=some ⟨true,rD⟩ :=
    WordPush.eval_push 0 false rC
  have hD19 : rD 19=List.replicate (n-1) true := by simpa [rD,finishPrefixed] using hC19
  have hD0 : rD 0=false::tags := by simp [rD,finishPrefixed,finishDropped,finishCopied,copyRegisters,finishMoved,MinCut.Word.moveRegisters]
  have hlast0 := MinCut.Word.eval_move (![19,0] : Fin 2 → Fin 20) (by decide)
    (List.replicate (n-1) true) (false::tags) rD hD19 hD0
  have hlast : (WordMove.program.mapRegisters (![19,0] : Fin 2 → Fin 20)).eval
      (2*(n-1)+2) ⟨.read,rD⟩=some ⟨.halt,finishOutput n tags r⟩ := by
    simpa only [List.length_replicate,MinCut.Word.addProgram,finishOutput,rD] using hlast0
  have hfourth := sequence_eval (WordPush.program (0 : Fin 20) false)
    (WordMove.program.mapRegisters (![19,0] : Fin 2 → Fin 20)) _ _ _ _ _ hpush hlast
  have hthird := sequence_eval (WordDrop.program (19 : Fin 20))
    (sequence (WordPush.program (0 : Fin 20) false) (WordMove.program.mapRegisters (![19,0] : Fin 2 → Fin 20)))
    _ _ _ _ _ hdrop' hfourth
  have hsecond := sequence_eval (copyProgram (![1,19,18] : Fin 3 → Fin 20))
    (sequence (WordDrop.program (19 : Fin 20))
      (sequence (WordPush.program (0 : Fin 20) false) (WordMove.program.mapRegisters (![19,0] : Fin 2 → Fin 20))))
    _ _ _ _ _ hcopy hthird
  have hfirst := sequence_eval (WordMove.program.mapRegisters (![3,0] : Fin 2 → Fin 20))
    (sequence (copyProgram (![1,19,18] : Fin 3 → Fin 20)) (sequence (WordDrop.program (19 : Fin 20))
      (sequence (WordPush.program (0 : Fin 20) false) (WordMove.program.mapRegisters (![19,0] : Fin 2 → Fin 20)))))
    _ _ _ _ _ hmove hsecond
  convert hfirst using 1 <;> congr 1 <;> dsimp only [finishClock] <;> omega

theorem finishOutput_frame (n : Nat) (tags : List Bool) (r : Registers) (i : Fin 20)
    (h0 : i≠0) (h3 : i≠3) (h18 : i≠18) (h19 : i≠19) : finishOutput n tags r i=r i := by
  simp [finishOutput,finishPrefixed,finishDropped,finishCopied,finishMoved,
    MinCut.Word.moveRegisters,copyRegisters,Function.update,h0,h3,h18,h19]

theorem finishOutput_small (n : Nat) (tags : List Bool) (r : Registers) (h : Small n r) :
    Small n (finishOutput n tags r) := by
  intro i h0 h3
  by_cases h19 : i=19
  · subst i
    simp [finishOutput,MinCut.Word.moveRegisters]
  · by_cases h18 : i=18
    · subst i
      simp [finishOutput,finishPrefixed,finishDropped,finishCopied,finishMoved,
        MinCut.Word.moveRegisters,copyRegisters]
    · simpa only [finishOutput_frame n tags r i h0 h3 h18 h19] using h i h0 h3

theorem finish_runs (n : Nat) (tags : List Bool) (r : Registers)
    (h0 : r 0=[]) (hn : r 1=List.replicate n true) (h3 : r 3=tags.reverse) (hsmall : Small n r) :
    finish.Runs (2*tags.length+11*n+22) r (fun final =>
      final 0=List.replicate (n-1) true++false::tags ∧ final 2=r 2 ∧ final 3=[] ∧ Small n final) := by
  have hh : finish.Runs (finishClock n tags r) r (fun final =>
      final 0=List.replicate (n-1) true++false::tags ∧ final 2=r 2 ∧ final 3=[] ∧ Small n final) := by
    refine ⟨_,finish_eval n tags r h0 hn h3,?_,?_,?_,finishOutput_small n tags r hsmall⟩
    · simp [finishOutput,MinCut.Word.moveRegisters]
    · exact finishOutput_frame n tags r 2 (by decide) (by decide) (by decide) (by decide)
    · simp [finishOutput,finishPrefixed,finishDropped,finishCopied,finishMoved,
        MinCut.Word.moveRegisters,copyRegisters]
  apply hh.mono
  have h18 := hsmall 18 (by decide) (by decide)
  have h19 := hsmall 19 (by decide) (by decide)
  dsimp only [finishClock]
  omega

end QuartetApprox.AnchorInputMachine
