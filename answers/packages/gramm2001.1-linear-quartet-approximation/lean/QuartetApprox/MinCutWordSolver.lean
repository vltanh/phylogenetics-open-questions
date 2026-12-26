module
public import QuartetApprox.MinCutWordTreeFork
public import QuartetApprox.MinCutWordTreeEvaluate
public import QuartetApprox.MinCutWordBackendMachine
@[expose] public section
namespace QuartetApprox.MinCut.Word.Solver
open WordProgram

def body := TreeBody.program TreeFork.program
def program := TreeEvaluate.program body
def wordConstant : Nat := 30000*101^7

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem runs_storage (parent : Problem) (valid : parent.Valid) :
    ∃ t : Tree Nat,parent.Solution t ∧ program.Runs (30000*(LocalStorage.budget parent.wire.length+1)^7)
      (initialRegisters parent.wire) (fun out => out 0=outputCode t) := by
  let L := parent.wire.length
  let S := LocalStorage.budget L
  let T := 13000*(S+1)^6+200*(S+1)
  have linearBudget : 2*L+1≤S := LocalStorage.budget_linear L
  have initialBound : WordBound S (initialRegisters (K := 63) parent.wire) := by
    intro i
    by_cases hi : i=0
    · subst i
      simp only [initialRegisters,ite_true]
      omega
    · simp only [initialRegisters,hi,ite_false,List.length_nil]
      exact Nat.zero_le _
  have bodyCorrect : DepthFirst.BodyCorrect body 50 48 L S T :=
    TreeBody.correct TreeFork.program L S (13000*(S+1)^6) (TreeFork.correct L S le_rfl)
  have run := TreeEvaluate.runs_program body parent valid S T bodyCorrect (initialRegisters parent.wire) initialBound
    (by simp [initialRegisters]) (by simp [initialRegisters]) (by simp [initialRegisters]) (by simp [initialRegisters]) le_rfl
  have powerOne : 1≤(S+1)^6 := Nat.one_le_pow 6 (S+1) (by omega)
  have powerFive : 1≤(S+1)^5 := Nat.one_le_pow 5 (S+1) (by omega)
  have linearSix : S+1≤(S+1)^6 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) powerFive
  have term : T+3≤13203*(S+1)^6 := by dsimp only [T]; omega
  have product : 2*L*(T+3)≤26406*(S+1)^7 := by
    calc
      _ ≤ (2*(S+1))*(13203*(S+1)^6) := Nat.mul_le_mul (by omega) term
      _ = _ := by ring
  have powerSix : 1≤(S+1)^6 := powerOne
  have linearSeven : S+1≤(S+1)^7 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) powerSix
  have clock : 2*parent.wire.length*(T+3)+20*(S+1)+4≤30000*(S+1)^7 := by
    change 2*L*(T+3)+20*(S+1)+4≤30000*(S+1)^7
    omega
  obtain ⟨last,exec,t,solution,output,bound⟩ := run.mono clock
  exact ⟨t,solution,last,exec,output⟩

theorem polynomial_budget (L : Nat) : 30000*(LocalStorage.budget L+1)^7≤wordConstant*(L+1)^21 := by
  have one : 1≤(L+1)^3 := Nat.one_le_pow 3 (L+1) (by omega)
  have base : LocalStorage.budget L+1≤101*(L+1)^3 := by unfold LocalStorage.budget; omega
  calc
    _ ≤ 30000*(101*(L+1)^3)^7 := Nat.mul_le_mul_left 30000 (Nat.pow_le_pow_left base 7)
    _ = _ := by unfold wordConstant; ring

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem runs_polynomial (parent : Problem) (valid : parent.Valid) :
    ∃ t : Tree Nat,parent.Solution t ∧ program.Runs (wordConstant*(parent.wire.length+1)^21)
      (initialRegisters parent.wire) (fun out => out 0=outputCode t) := by
  obtain ⟨t,solution,run⟩ := runs_storage parent valid
  exact ⟨t,solution,run.mono (polynomial_budget parent.wire.length)⟩

set_option maxRecDepth 16000 in
set_option synthInstance.maxSize 30000 in
set_option maxHeartbeats 5000000 in
theorem program_finite : Finite (Control program) := by
  letI : Fintype (Control TreeFork.program) := TreeFork.programFintype
  letI : Fintype (Control body) := by infer_instance
  exact TreeEvaluate.program_finite body

noncomputable def programFintype : Fintype (Control program) := by
  letI : Finite (Control program) := program_finite
  exact Fintype.ofFinite _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- One original tape Machine implements the entire actual recursive
minimum-cut solver on the unchanged serialized local input. -/
theorem uniform_machine :
    ∃ M : Machine,∃ C d : Nat,∀ p : Problem,p.Valid → ∃ t : Tree Nat,p.Solution t ∧
      QuartetApprox.executes M p.wire (outputCode t) (C*(p.wire.length+1)^d) := by
  letI : Fintype (Control program) := programFintype
  exact BackendMachine.uniform_backend program wordConstant 21 runs_polynomial

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem local_machine :
    ∃ M : Machine,∃ C d : Nat,∀ vs : List Nat,∀ qs : List (Request Nat),vs.Nodup → vs≠[] →
      (∀ q∈qs,[q.close₁,q.close₂,q.far].Nodup) → (∀ q∈qs,∀ x∈[q.close₁,q.close₂,q.far],x∈vs) →
      ∃ t : Tree Nat,(labels t).Perm vs ∧ RecursiveMinCut qs t ∧
        QuartetApprox.executes M (LocalBounds.inputWord vs qs) (outputCode t)
          (C*((LocalBounds.inputWord vs qs).length+1)^d) := by
  obtain ⟨M,C,d,run⟩ := uniform_machine
  refine ⟨M,C,d,?_⟩
  intro vs qs unique nonempty proper covered
  let p : Problem := ⟨vs,qs⟩
  obtain ⟨t,solution,exec⟩ := run p ⟨unique,nonempty,proper,covered⟩
  exact ⟨t,solution.1,solution.2,exec⟩

end QuartetApprox.MinCut.Word.Solver
