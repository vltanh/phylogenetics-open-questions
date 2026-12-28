module
public import QuartetApprox.TreeWordGlobalEvaluateCode
public import QuartetApprox.TreeWordGlobalGuard
@[expose] public section
namespace QuartetApprox.TreeWordGlobal
open WordProgram TreeWordClasses TreeWordLocalCollection TreeWordEnumerate
set_option maxRecDepth 16000
set_option synthInstance.maxSize 60000

def bodyFinish (b R count : Nat) (countR : count ≤ R) (backend installer : Machine) (T : Tree Nat)
    (q : Control (TreeWordGlobalGuard.program (layout b R))) :=
  chooseProgram (evaluateProgram b R count countR backend installer T) (haltProgram (registers b R))
    (TreeWordGlobalGuard.accepted (layout b R) q)
def bodyProgram (b R count : Nat) (countR : count ≤ R) (backend installer : Machine) (T : Tree Nat) :=
  branch (TreeWordGlobalGuard.program (layout b R)) (bodyFinish b R count countR backend installer T)
def bodyClock (b R count n CB dB CI dI S : Nat) (T : Tree Nat) :=
  TreeWordGlobalGuard.clock b S+evaluateClock b R count n CB dB CI dI S T+1

theorem guard_not_ge32 (b R : Nat) (j : Fin (registers b R+1)) (hj : 32 ≤ j.val) :
    j∉TreeWordGlobalGuard.writes (layout b R) := by
  simp only [TreeWordGlobalGuard.writes,Finset.mem_insert,Finset.mem_singleton,not_or]
  refine ⟨?_,?_,?_⟩
  · intro he; have hv := congrArg Fin.val he; change j.val=29 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change j.val=30 at hv; omega
  · intro he; have hv := congrArg Fin.val he; change j.val=31 at hv; omega

theorem reads_ge32 (b R : Nat) (j : Fin (registers b R+1)) (hj : j∈reads b R) : 32 ≤ j.val := by
  simp only [reads,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 32 ≤ 32; decide
  · change 32 ≤ 33; decide
  · change 32 ≤ 44; decide
  · change 32 ≤ 45; decide
  · change 32 ≤ 49; decide
  · change 32 ≤ 50; decide
  · change 32 ≤ 56+width b R; omega

theorem indices_congr {K : Nat} (layers : List (Layer K)) (tuple : List Nat)
    (r final : RegisterFile K) (indices : Indices layers tuple r)
    (same : ∀ layer∈layers,final layer.index=r layer.index) : Indices layers tuple final := by
  induction indices with
  | nil => exact List.Forall₂.nil
  | @cons layer value layers tuple head tail ih =>
    exact List.Forall₂.cons ((same layer List.mem_cons_self).trans head)
      (ih (fun layer hl => same layer (List.mem_cons_of_mem _ hl)))

/-- Invalid anchor tuples are rejected by real comparisons. Accepted
tuples run the complete candidate/scorer/minimum program and record its
mathematical certificate in the proof invariant. -/
theorem body_runs (b R count : Nat) (countR : count ≤ R)
    (backend installer : Machine) (CB dB CI dI : Nat) (backendSpec : TreeWordLocalBackend.Spec backend CB dB)
    (T : Tree Nat) (valid : onLabels b T) (installerSpec : TreeWordInstallerCall.Spec b T installer CI dI)
    (n S : Nat) (data : Profile) (tuple : List Nat) (bounded : Bounded tuple (Loops.bounds b count n (edgeCount b)))
    (r : RegisterFile (registers b R)) (small : WordBound S r)
    (indices : Indices (Loops.layers b R count countR) tuple r)
    (memorySize : memory b (inputCode 3 n data).length ≤ S)
    (baseline : ℚ) (visited : List Token) (code : Code b R (edgeCount b) n data baseline visited r) :
    (bodyProgram b R count countR backend installer T).Runs (bodyClock b R count n CB dB CI dI S T) r
      (fun final => StreamFrame (Loops.bodyWrites b R) final r ∧ WordBound S final ∧
        Code b R (edgeCount b) n data baseline (⟨T,count,tuple⟩::visited) final) := by
  have anchorWords := (Loops.decode b R count countR n (edgeCount b) tuple r bounded indices).2.2.1
  obtain ⟨guarded,hguard,accepted,hsmall,hframe⟩ := TreeWordGlobalGuard.eval_program (layout b R) (layout_valid b R)
    (Loops.tupleAnchors b tuple) S r small anchorWords
  have hcode : Code b R (edgeCount b) n data baseline visited guarded.registers := code.congr_reads (by
    intro j hj; exact hframe j (guard_not_ge32 b R j (reads_ge32 b R j hj)))
  have guardFrame : StreamFrame (Loops.bodyWrites b R) guarded.registers r := by
    intro j hj
    have high := (not_bodyWrites_protected b R j hj).1
    exact hframe j (guard_not_ge32 b R j (by omega))
  have guardIndices : Indices (Loops.layers b R count countR) tuple guarded.registers :=
    indices_congr _ _ r guarded.registers indices (by
      intro layer hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      have high := Loops.phase_ge56 b R 0 (Loops.coordinate b R count countR i)
      exact hframe _ (guard_not_ge32 b R _ (by change 32 ≤ (Loops.phase b R 0 (Loops.coordinate b R count countR i)).val; omega)))
  let post := fun final => StreamFrame (Loops.bodyWrites b R) final r ∧ WordBound S final ∧
    Code b R (edgeCount b) n data baseline (⟨T,count,tuple⟩::visited) final
  have continuation : (bodyFinish b R count countR backend installer T guarded.state).Runs
      (evaluateClock b R count n CB dB CI dI S T) guarded.registers post := by
    cases flag : TreeWordGlobalGuard.accepted (layout b R) guarded.state with
    | true =>
      have ordered := accepted.mp flag
      have heval := evaluate_code_runs b R count countR backend installer CB dB CI dI backendSpec T valid installerSpec
        n S data tuple bounded ordered guarded.registers hsmall guardIndices memorySize baseline visited hcode
      have actual : (evaluateProgram b R count countR backend installer T).Runs
          (evaluateClock b R count n CB dB CI dI S T) guarded.registers post := heval.post (by
        intro final hp
        refine ⟨?_,hp.2.1,hp.2.2⟩
        intro j hj
        exact (hp.1 j hj).trans (guardFrame j hj))
      have hh := runs_choose_yes (evaluateProgram b R count countR backend installer T)
        (haltProgram (registers b R)) _ guarded.registers post actual
      simpa only [bodyFinish,flag] using hh
    | false =>
      have rejected : ¬StrictMono (Loops.tupleAnchors b tuple) := by
        intro ordered
        have yes := accepted.mpr ordered
        rw [flag] at yes
        contradiction
      have hhalt : (haltProgram (registers b R)).Runs 1 guarded.registers post :=
        ⟨⟨(),guarded.registers⟩,rfl,guardFrame,hsmall,hcode.add_rejected ⟨T,count,tuple⟩ rejected⟩
      have hbudget : 1 ≤ evaluateClock b R count n CB dB CI dI S T := by
        unfold evaluateClock TreeWordRootedScoreCall.clock TreeWordMinimum.clock
        omega
      have hh := runs_choose_no (evaluateProgram b R count countR backend installer T)
        (haltProgram (registers b R)) _ guarded.registers post (hhalt.mono hbudget)
      simpa only [bodyFinish,flag] using hh
  exact runs_branch (TreeWordGlobalGuard.program (layout b R)) (bodyFinish b R count countR backend installer T)
    (TreeWordGlobalGuard.clock b S) _ r guarded post hguard continuation

end QuartetApprox.TreeWordGlobal
