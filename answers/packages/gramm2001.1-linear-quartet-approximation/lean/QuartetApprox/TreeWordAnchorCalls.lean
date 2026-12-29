module
public import QuartetApprox.TreeWordAnchorLayout
public import QuartetApprox.MachineAnchorCandidateFrame
@[expose] public section
namespace QuartetApprox.TreeWordAnchor
open WordProgram
open TreeWordRelabel (unary)
set_option maxRecDepth 4000
set_option synthInstance.maxSize 10000

def QueryClean (r : Registers) : Prop :=
  ∀ i∈TreeWordScoreLoops.setupReads.erase 15,r (scoreSlots i)=[]

def PrepSmall (n : Nat) (r : Registers) : Prop :=
  ∀ i : Fin 20,i≠0 → i≠2 → i≠3 →
    (r (candidateSlots (AnchorCandidateMachine.inputSlots i))).length≤ n

def candidateProgram (M : Machine) := (AnchorCandidateMachine.program M).mapRegisters candidateSlots

theorem query_clean_setup (t : Tree Nat) (r : Registers) (h : QueryClean r)
    (treeCode : r 15=outputCode t) : TreeWordScoreLoops.Setup t (fun i => r (scoreSlots i)) := by
  intro i hi
  by_cases h15 : i=15
  · subst i
    simpa [TreeWordScoreLoops.setupWord,scoreSlots] using treeCode
  · simpa only [TreeWordScoreLoops.setupWord,h15,ite_false] using h i (Finset.mem_erase.mpr ⟨h15,hi⟩)

theorem setup_query_clean (t : Tree Nat) (r : Registers)
    (h : TreeWordScoreLoops.Setup t (fun i => r (scoreSlots i))) : QueryClean r := by
  intro i hi
  have hm := Finset.mem_erase.mp hi
  simpa only [TreeWordScoreLoops.setupWord,hm.1,ite_false] using h i hm.2

theorem candidate_outside_query : ∀ i∈TreeWordScoreLoops.setupReads.erase 15,
    ¬∃ j,candidateSlots j=scoreSlots i := by decide

theorem minimum_outside_query : ∀ i∈TreeWordScoreLoops.setupReads,
    ¬∃ j∈TreeWordMinimum.writes,minimumSlots j=scoreSlots i := by decide

theorem candidate_call_runs (M : Machine) (n a C d S : Nat) (data : Profile) (ha : a< n)
    (inputSize : (inputCode 4 n data).length≤ S) (R : Tree Nat) (valid : onLabels (n-1) R)
    (exec : executes M (inputCode 3 (n-1) (normalizedAnchorData a data)) (outputCode R)
      (C*((inputCode 3 (n-1) (normalizedAnchorData a data)).length+1)^d))
    (codeSize : (outputCode (anchorCandidate a R)).length≤ S)
    (r : Registers) (input : r 15=inputCode 4 n data) (anchor : r 36=unary a)
    (ready : QueryClean r) (prep : PrepSmall n r) (acc : r 45=[]) (bound : WordBound S r) :
    (candidateProgram M).Runs (AnchorCandidateMachine.polyClock C d S) r (fun final =>
      final 15=outputCode (anchorCandidate a R) ∧ QueryClean final ∧ PrepSmall n final ∧
      final 45=[] ∧ WordBound S final ∧ final 36=r 36 ∧
      ∀ j : Fin 66,(¬∃ i,candidateSlots i=j) → final j=r j) := by
  have nS : n≤ S := (inputCode_n_le n data).trans inputSize
  have hsmall : ∀ i : Fin 20,i≠0 → i≠3 →
      (r (candidateSlots (AnchorCandidateMachine.inputSlots i))).length≤ n := by
    intro i hi0 hi3
    by_cases hi2 : i=2
    · subst i
      simpa [AnchorCandidateMachine.inputSlots,candidateSlots,anchor,unary] using Nat.le_of_lt ha
    · exact prep i hi0 hi2 hi3
  have hr := AnchorCandidateMachine.candidate_runs_saved M candidateSlots candidateSlots_injective n a C d S data ha
    inputSize R valid exec r input anchor hsmall (by simpa [candidateSlots,acc])
    ⟨bound _,bound _,bound _⟩
  exact hr.post (by
    intro final hp
    rcases hp with ⟨hout,hanchor,hsmall,hacc,h20,h21,h22,hframe⟩
    refine ⟨hout,?_,?_,hacc,?_,hanchor,hframe⟩
    · intro i hi
      rw [hframe _ (candidate_outside_query i hi)]
      exact ready i hi
    · intro i hi0 hi2 hi3
      exact hsmall i hi0 hi3
    · intro j
      by_cases hj : ∃ i,candidateSlots i=j
      · obtain ⟨i,rfl⟩ := hj
        by_cases hi0 : i=0
        · subst i
          simpa only [hout] using codeSize
        by_cases hi3 : i=3
        · subst i
          simpa only [hacc,List.length_nil] using Nat.zero_le S
        by_cases hi20 : i.val<20
        · let k : Fin 20 := ⟨i.val,hi20⟩
          have hik : AnchorCandidateMachine.inputSlots k=i := Fin.ext rfl
          have hk0 : k≠0 := by
            intro hk
            have hi : i=0 := hik.symm.trans (congrArg AnchorCandidateMachine.inputSlots hk)
            exact hi0 hi
          have hk3 : k≠3 := by
            intro hk
            have hi : i=3 := hik.symm.trans (congrArg AnchorCandidateMachine.inputSlots hk)
            exact hi3 hi
          simpa only [hik] using (hsmall k hk0 hk3).trans nS
        · have hv : i.val=20 ∨ i.val=21 ∨ i.val=22 := by omega
          rcases hv with hv | hv | hv
          · have hi : i=20 := Fin.ext hv
            subst i
            simpa only [h20,List.length_nil] using Nat.zero_le S
          · have hi : i=21 := Fin.ext hv
            subst i
            simpa only [h21,List.length_nil] using Nat.zero_le S
          · have hi : i=22 := Fin.ext hv
            subst i
            simpa only [h22,List.length_nil] using Nat.zero_le S
      · rw [hframe j hj]
        exact bound j)

theorem score_call_runs (n S : Nat) (data : Profile) (t : Tree Nat) (valid : onLabels n t)
    (nS : n≤ S) (size : (outputCode t).length≤ S) (inputSize : (inputCode 4 n data).length≤ S)
    (r : Registers) (bound : WordBound S r) (ready : QueryClean r)
    (treeCode : r 15=outputCode t) (input : r 18=inputCode 4 n data) :
    scoreProgram.Runs (TreeWordScore.clock S) r (fun final =>
      final 15=outputCode t ∧ final 20=unary (score 4 n data t) ∧ final 18=[] ∧
      QueryClean final ∧ WordBound S final ∧
      ∀ j : Fin 66,(¬∃ i,scoreSlots i=j) → final j=r j) := by
  have hr := TreeWordScore.score_runs_saved scoreSlots scoreSlots_injective n S data t valid nS size r
    input (query_clean_setup t r ready treeCode) (by intro i _ _; exact bound _) (bound 20)
  exact hr.post (by
    intro final hp
    have hcode : final 15=outputCode t := TreeWordScoreLoops.Setup.tree t (fun i => final (scoreSlots i)) hp.1
    refine ⟨hcode,hp.2.2.2.1,hp.2.2.1,setup_query_clean t final hp.1,?_,hp.2.2.2.2⟩
    intro j
    by_cases hj : ∃ i,scoreSlots i=j
    · obtain ⟨i,rfl⟩ := hj
      by_cases hi18 : i=18
      · subst i
        simpa only [hp.2.2.1,List.length_nil] using Nat.zero_le S
      by_cases hi20 : i=20
      · subst i
        simpa only [hp.2.2.2.1,TreeWordRelabel.unary_length] using (score_bound n data t).trans inputSize
      · exact hp.2.1 i hi18 hi20
    · rw [hp.2.2.2.2 j hj]
      exact bound j)

theorem minimum_call_runs (candidate best S : Nat) (r : Registers)
    (bound : WordBound S r) (ready : QueryClean r)
    (hscore : r 20=unary candidate) (hbest : r 33=unary best) :
    minimumProgram.Runs (TreeWordMinimum.clock S) r (fun final =>
      final 32=(if candidate< best then r 15 else r 32) ∧ final 33=unary (min candidate best) ∧
      QueryClean final ∧ WordBound S final ∧
      ∀ j : Fin 66,(¬∃ i∈TreeWordMinimum.writes,minimumSlots i=j) → final j=r j) := by
  have hr := TreeWordMinimum.minimum_runs_saved minimumSlots minimumSlots_injective
    candidate best S r hscore hbest (by intro i _; exact bound _)
  exact hr.post (by
    intro final hp
    refine ⟨hp.1,hp.2.1,?_,?_,hp.2.2.1⟩
    · intro i hi
      have hm := Finset.mem_erase.mp hi
      rw [hp.2.2.1 _ (minimum_outside_query i hm.2)]
      exact ready i hi
    · intro j
      by_cases hj : ∃ i∈TreeWordMinimum.writes,minimumSlots i=j
      · obtain ⟨i,hi,rfl⟩ := hj
        have hr : i∈TreeWordMinimum.reads :=
          (by decide : TreeWordMinimum.writes⊆TreeWordMinimum.reads) hi
        exact hp.2.2.2 i hr
      · rw [hp.2.2.1 j hj]
        exact bound j)

end QuartetApprox.TreeWordAnchor
