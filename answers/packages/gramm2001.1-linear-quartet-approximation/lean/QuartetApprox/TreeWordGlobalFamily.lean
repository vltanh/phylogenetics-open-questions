module
public import QuartetApprox.TreeWordGlobalBlock
public import QuartetApprox.TreeWordGlobalHistory
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram
set_option maxRecDepth 20000
set_option synthInstance.maxSize 60000

noncomputable def branchProgram (b R : Nat) (B : Backend) (a : Branch b R) :=
  blockProgram b R a.2.val (Nat.le_of_lt_succ a.2.isLt) B.machine (installerAt b a.1).machine (templateAt b a.1)
noncomputable def branchCoefficient (b R : Nat) (B : Backend) (a : Branch b R) : Nat :=
  bodyCoefficient b (templateAt b a.1) a.2.val B.constant (installerAt b a.1).constant+31*(b+2*a.2.val)
noncomputable def branchDegree (b R : Nat) (B : Backend) (a : Branch b R) : Nat :=
  B.degree+(installerAt b a.1).degree+8+(b+2*a.2.val)
noncomputable def familyCoefficient (b R : Nat) (B : Backend) : Nat := Finset.univ.sup (branchCoefficient b R B)
noncomputable def familyDegree (b R : Nat) (B : Backend) : Nat := Finset.univ.sup (branchDegree b R B)
noncomputable def familyBudget (b R : Nat) (B : Backend) (S : Nat) := familyCoefficient b R B*(S+1)^familyDegree b R B

@[instance_reducible] noncomputable def branchProgramFintype (b R : Nat) (B : Backend) (a : Branch b R) :
    Fintype (Control (branchProgram b R B a)) :=
  blockProgramFintype b R a.2.val (Nat.le_of_lt_succ a.2.isLt) B.machine (installerAt b a.1).machine (templateAt b a.1)

noncomputable def liftedBranch (b R : Nat) (B : Backend) (a : Branch b R) := family (branchProgram b R B) a
noncomputable def searchProgram (b R : Nat) (B : Backend) := chain (liftedBranch b R B) (branches b R)
noncomputable def searchClock (b R : Nat) (B : Backend) (S : Nat) :=
  (branches b R).length*(familyBudget b R B S+1)+1

theorem branchClock_le (b R : Nat) (B : Backend) (a : Branch b R) (S : Nat) :
    blockClock b R a.2.val B.constant B.degree (installerAt b a.1).constant (installerAt b a.1).degree S (templateAt b a.1) ≤
      familyBudget b R B S := by
  have hc : branchCoefficient b R B a ≤ familyCoefficient b R B := Finset.le_sup (Finset.mem_univ a)
  have hd : branchDegree b R B a ≤ familyDegree b R B := Finset.le_sup (Finset.mem_univ a)
  exact Nat.mul_le_mul hc (pow_le_pow_right' (by omega : 1 ≤ S+1) hd)

/-- The static template/count family contains only instantiated concrete
controllers. Runtime input is handled by the literal nested tuple loops. -/
theorem search_runs (b R : Nat) (B : Backend) (n S : Nat) (data : Profile)
    (r : RegisterFile (registers b R)) (small : WordBound S r)
    (memorySize : memory b (inputCode 3 n data).length ≤ S)
    (baseline : ℚ) (visited : List Token) (code : Code b R (edgeCount b) n data baseline visited r) :
    (searchProgram b R B).Runs (searchClock b R B S) r (fun final =>
      WordBound S final ∧ Code b R (edgeCount b) n data baseline (fullHistory b R n visited) final) := by
  have hh := chain_runs (liftedBranch b R B) (fun a history => historyBlock b R a n history)
    (fun history f => WordBound S f ∧ Code b R (edgeCount b) n data baseline history f)
    (familyBudget b R B S) (by
      intro a history f hf
      have he := block_runs b R a.2.val (Nat.le_of_lt_succ a.2.isLt) B.machine (installerAt b a.1).machine
        B.constant B.degree (installerAt b a.1).constant (installerAt b a.1).degree B.correct
        (templateAt b a.1) (template_valid b a.1) (installerAt b a.1).correct n S data f hf.1 memorySize baseline history hf.2
      exact runs_family (branchProgram b R B) a _ f _ (he.mono (branchClock_le b R B a S)))
    (branches b R) visited r ⟨small,code⟩
  exact hh

theorem searchClock_polynomial (b R : Nat) (B : Backend) (S : Nat) :
    searchClock b R B S ≤ ((branches b R).length*(familyCoefficient b R B+1)+1)*(S+1)^familyDegree b R B := by
  have hone : 1 ≤ (S+1)^familyDegree b R B := Nat.one_le_pow _ _ (by omega)
  unfold searchClock familyBudget
  nlinarith

@[instance_reducible] noncomputable def searchProgramFintype (b R : Nat) (B : Backend) :
    Fintype (Control (searchProgram b R B)) := by
  letI (a : Branch b R) := branchProgramFintype b R B a
  letI : Finite (Σ a : Branch b R,Control (branchProgram b R B a)) := inferInstance
  exact inferInstance

end QuartetApprox.TreeWordGlobal
