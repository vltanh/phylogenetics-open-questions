module
public import QuartetApprox.MachineAnchorPreprocess
public import QuartetApprox.MachineWordCallFresh
public import QuartetApprox.TreeWordRelabel
@[expose] public section
namespace QuartetApprox.AnchorCandidateMachine
open WordProgram

def inputSlots : Fin 20 → Fin 23 := fun i => ⟨i.val,by omega⟩
def callSlots : Fin 4 → Fin 23 := ![0,20,21,22]
def relabelSlots : Fin 4 → Fin 23 := ![0,2,20,21]

theorem inputSlots_injective : Function.Injective inputSlots := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 23 => x.val) h)
theorem callSlots_injective : Function.Injective callSlots := by decide
theorem relabelSlots_injective : Function.Injective relabelSlots := by decide

def preprocess := AnchorInputMachine.program.mapRegisters inputSlots
def call (M : Machine) := (MachineCall.program M).mapRegisters callSlots
def relabel := TreeWordRelabel.program.mapRegisters relabelSlots

/-- The actual source candidate computation: original quartet input to
normalized rooted input, a call through the supplied original transition
table, and literal expansion/attachment of the returned tree code. -/
def program (M : Machine) := sequence preprocess (sequence (call M) relabel)

set_option maxRecDepth 10000 in
theorem program_finite (M : Machine) : Finite (Control (program M)) := by
  letI := AnchorInputMachine.programFintype
  infer_instance

def Small (n : Nat) (r : RegisterFile 22) : Prop :=
  ∀ i : Fin 20,i≠0 → i≠3 → (r (inputSlots i)).length≤n

theorem normalized_input_length_le (n a : Nat) (data : Profile) (ha : a<n) :
    (inputCode 3 (n-1) (normalizedAnchorData a data)).length≤(inputCode 4 n data).length := by
  have hs : (selectedAnchorValues n a data).length≤(choose 4 (List.range n)).length :=
    List.length_filterMap_le _ _
  have he := congrArg List.length (selectedAnchorValues_order n a ha data)
  simp only [List.length_map] at he
  rw [inputCode_length_tagStream,inputCode_length_tagStream]
  omega

def clock (n : Nat) (data : Profile) (rootedInput : List Bool) (fuel : Nat) (r : RegisterFile 22) : Nat :=
  1000*((inputCode 4 n data).length+1)^5+
    ((r 20).length+(r 21).length+(r 22).length+200*(rootedInput.length+fuel+1)+60*(n+1)^2+1)+1

/-- Complete execution of one anchor candidate. The rooted tree is the
output of the supplied machine, rather than a computation oracle. All
preprocessing size bounds are restored; the three call words are empty. -/
theorem candidate_runs (M : Machine) (n a : Nat) (data : Profile) (ha : a<n)
    (R : Tree Nat) (valid : onLabels (n-1) R) (fuel : Nat)
    (exec : executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode R) fuel)
    (r : RegisterFile 22) (input : r 0=inputCode 4 n data)
    (anchor : r 2=List.replicate a true) (small : Small n r) (acc : (r 3).length≤n) :
    (program M).Runs (clock n data (inputCode 3 (n-1) (normalizedAnchorData a data)) fuel r) r
      (fun final => final 0=outputCode (anchorCandidate a R) ∧ final 2=r 2 ∧ Small n final ∧
        final 3=[] ∧ final 20=[] ∧ final 21=[] ∧ final 22=[]) := by
  obtain ⟨first,hfirst,hp⟩ := AnchorInputMachine.program_runs_frame inputSlots inputSlots_injective
    n a data ha r input anchor small acc
  let called : RegisterFile 22 := Function.extend callSlots (initialRegisters (outputCode R)) first.registers
  have hcall := MachineCall.eval_call_frame_fresh M callSlots callSlots_injective
    (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode R) fuel exec first.registers hp.1
  have hcallBudget : (first.registers (callSlots 1)).length+(first.registers (callSlots 2)).length+
      (first.registers (callSlots 3)).length=
      (r 20).length+(r 21).length+(r 22).length := by
    have outside (j : Fin 23) (hj : 20≤j.val) : ¬∃ i,inputSlots i=j := by
      rintro ⟨i,hi⟩
      have he := congrArg Fin.val hi
      dsimp [inputSlots] at he
      omega
    simp only [callSlots,Matrix.cons_val]
    rw [hp.2.2.2.2 20 (outside 20 (by decide)),hp.2.2.2.2 21 (outside 21 (by decide)),
      hp.2.2.2.2 22 (outside 22 (by decide))]
  rw [hcallBudget] at hcall
  have called_small (i : Fin 20) (hi0 : i≠0) : called (inputSlots i)=first.registers (inputSlots i) := by
    apply Function.extend_apply'
    rintro ⟨j,hj⟩
    fin_cases j <;> simp only [callSlots,Matrix.cons_val] at hj
    all_goals
      have he := congrArg Fin.val hj
      dsimp [inputSlots] at he
      first | exact hi0 (Fin.ext he.symm) | omega
  have called0 : called 0=outputCode R := by
    simpa [called,callSlots,initialRegisters] using callSlots_injective.extend_apply
      (initialRegisters (outputCode R)) first.registers (0 : Fin 4)
  have called2 : called 2=List.replicate a true :=
    (called_small 2 (by decide)).trans (hp.2.1.trans anchor)
  have called20 : called 20=[] := by
    simpa [called,callSlots,initialRegisters] using callSlots_injective.extend_apply
      (initialRegisters (outputCode R)) first.registers (1 : Fin 4)
  have called21 : called 21=[] := by
    simpa [called,callSlots,initialRegisters] using callSlots_injective.extend_apply
      (initialRegisters (outputCode R)) first.registers (2 : Fin 4)
  have called22 : called 22=[] := by
    simpa [called,callSlots,initialRegisters] using callSlots_injective.extend_apply
      (initialRegisters (outputCode R)) first.registers (3 : Fin 4)
  have hlocal : (![outputCode R,TreeWordRelabel.unary a,[],[]] : RegisterFile 3)=
      (fun i => called (relabelSlots i)) := by
    funext i
    fin_cases i <;> simp only [relabelSlots,Matrix.cons_val]
    · exact called0.symm
    · exact called2.symm
    · exact called20.symm
    · exact called21.symm
  have embedded : Function.extend relabelSlots ![outputCode R,TreeWordRelabel.unary a,[],[]] called=called := by
    rw [hlocal]
    exact extend_registerFile_self relabelSlots relabelSlots_injective called
  let result : RegisterFile 22 := Function.extend relabelSlots
    ![outputCode (anchorCandidate a R),TreeWordRelabel.unary a,[],[]] called
  have hrel := TreeWordRelabel.eval_relabel_frame relabelSlots relabelSlots_injective called n a ha R valid
  have hrel' : relabel.eval (60*(n+1)^2) ⟨relabel.start,called⟩=some ⟨.halt,result⟩ := by
    simpa only [relabel,WordProgram.mapRegisters,TreeWordRelabel.program,WordConfig.mapRegisters,embedded,anchorCandidate,result] using hrel
  have hlast := sequence_eval (call M) relabel _ _ _ _ _ hcall hrel'
  have hall := sequence_eval preprocess (sequence (call M) relabel) _ _ _ _ _ hfirst hlast
  have result_small (i : Fin 20) (hi0 : i≠0) (hi2 : i≠2) :
      result (inputSlots i)=first.registers (inputSlots i) := by
    have outside : ¬∃ j,relabelSlots j=inputSlots i := by
      rintro ⟨j,hj⟩
      fin_cases j <;> simp only [relabelSlots,Matrix.cons_val] at hj
      all_goals
        have he := congrArg Fin.val hj
        dsimp [inputSlots] at he
        first | exact hi0 (Fin.ext he.symm) | exact hi2 (Fin.ext he.symm) | omega
    exact (Function.extend_apply' _ _ _ outside).trans (called_small i hi0)
  refine ⟨(⟨.halt,result⟩ : WordConfig 22 TreeWordRelabelState).mapState
      (fun q => SequenceState.second (SequenceState.second q)),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [program,clock,WordConfig.mapState,WordConfig.mapRegisters,called,WordProgram.sequence,preprocess] using hall
  · exact relabelSlots_injective.extend_apply _ _ 0
  · exact (relabelSlots_injective.extend_apply _ _ 1).trans anchor.symm
  · intro i hi0 hi3
    by_cases hi2 : i=2
    · subst i
      have h2 : result 2=TreeWordRelabel.unary a := relabelSlots_injective.extend_apply _ _ 1
      change (result 2).length≤n
      rw [h2]
      simpa only [TreeWordRelabel.unary,List.length_replicate] using Nat.le_of_lt ha
    · change (result (inputSlots i)).length≤n
      rw [result_small i hi0 hi2]
      exact hp.2.2.1 i hi0 hi3
  · exact (result_small 3 (by decide) (by decide)).trans hp.2.2.2.1
  · exact relabelSlots_injective.extend_apply _ _ 2
  · exact relabelSlots_injective.extend_apply _ _ 3
  · exact (Function.extend_apply' _ _ _ (by decide)).trans called22

end QuartetApprox.AnchorCandidateMachine
