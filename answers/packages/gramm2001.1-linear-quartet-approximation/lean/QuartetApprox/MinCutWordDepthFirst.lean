module
public import QuartetApprox.MinCutWordDepthFirstDefs
@[expose] public section
namespace QuartetApprox.MinCut.Word.DepthFirst
open WordProgram
variable {K : Nat} {Q : Type}

/-- A concrete body execution exposes which actual leaf or minimum-cut
split it performed. This contract is instantiated by the fixed byte program. -/
def BodyCorrect (P : WordProgram K Q) (agenda output : Fin (K+1)) (L S T : Nat) : Prop :=
  ∀ parent tail acc r,Forest.Bounded L (parent::tail) → WordBound S r →
    Code agenda output (parent::tail) acc r → acc.length+Forest.codeSize (parent::tail)≤S →
    P.Runs T r (fun out => ∃ after next,Forest.Step parent tail acc after next ∧
      Code agenda output after next out ∧ WordBound S out)

def Result (agenda output : Fin (K+1)) (ps : List Problem) (acc : List Bool) (S : Nat) (r : RegisterFile K) : Prop :=
  r agenda=[] ∧ WordBound S r ∧ ∃ trees,Forest.Solutions ps trees ∧ r output=(Forest.code trees).reverse++acc

set_option maxHeartbeats 4000000 in
theorem eval_loop (P : WordProgram K Q) (agenda output : Fin (K+1)) (L S T : Nat)
    (body : BodyCorrect P agenda output L S T) (ps : List Problem) (acc : List Bool) (r : RegisterFile K)
    (bounded : Forest.Bounded L ps) (size : WordBound S r) (code : Code agenda output ps acc r)
    (reserve : acc.length+Forest.codeSize ps≤S) :
    ∃ last : WordConfig K (State Q),(program P agenda).eval (Forest.nodes ps*(T+3)+2) ⟨.loop,r⟩=some last ∧
      Result agenda output ps acc S last.registers := by
  have solve : ∀ count : Nat,∀ ps acc r,Forest.nodes ps=count → Forest.Bounded L ps → WordBound S r →
      Code agenda output ps acc r → acc.length+Forest.codeSize ps≤S →
      ∃ last : WordConfig K (State Q),(program P agenda).eval (Forest.nodes ps*(T+3)+2) ⟨.loop,r⟩=some last ∧
        Result agenda output ps acc S last.registers := by
    intro count
    induction count using Nat.strong_induction_on with
    | ind count ih =>
      intro ps acc r countEq bounded size code reserve
      cases ps with
      | nil =>
        have empty : r agenda=[] := by simpa only [Forest.wire,List.map_nil,encodeWords_nil] using code.1
        refine ⟨⟨.halt,r⟩,?_,empty,size,[],List.Forall₂.nil,?_⟩
        · simpa only [Forest.nodes,List.map_nil,List.sum_nil,Nat.zero_mul,Nat.zero_add] using eval_empty P agenda r empty
        · simpa only [Forest.code,List.flatMap_nil,List.reverse_nil,List.nil_append] using code.2
      | cons parent tail =>
        have nonempty : r agenda≠[] := by
          intro empty
          have encoded : encodeWords ((parent::tail).map Problem.wire)=[] := code.1.symm.trans empty
          have nil := (encodeWords_empty_iff ((parent::tail).map Problem.wire)).mp encoded
          simp only [List.map_cons,List.cons_ne_nil] at nil
        obtain ⟨first,firstExec,after,next,step,nextCode,nextSize⟩ := body parent tail acc r bounded size code reserve
        have countStep := step.nodes parent tail acc after next
        have smaller : Forest.nodes after<count := by omega
        have nextBounded := step.bounded L parent tail acc after next bounded
        have potential := step.codeSize parent tail acc after next
        have nextReserve : next.length+Forest.codeSize after≤S := by omega
        obtain ⟨last,lastExec,lastPost⟩ := ih (Forest.nodes after) smaller after next first.registers rfl
          nextBounded nextSize nextCode nextReserve
        obtain ⟨cost,costBound,bridge⟩ := eval_body P agenda T r first firstExec
        have core := (bridge (Forest.nodes after*(T+3)+2)).trans lastExec
        have entire := (eval_nonempty P agenda r nonempty (cost+(Forest.nodes after*(T+3)+2))).trans core
        have clock : cost+(Forest.nodes after*(T+3)+2)+2≤Forest.nodes (parent::tail)*(T+3)+2 := by
          rw [countStep]
          nlinarith
        have padded := (program P agenda).eval_add_fuel _
          (Forest.nodes (parent::tail)*(T+3)+2-(cost+(Forest.nodes after*(T+3)+2)+2)) _ _ entire
        obtain ⟨trees,solutions,result⟩ := lastPost.2.2
        obtain ⟨beforeTrees,beforeSolutions,outputEq⟩ := step.lift_solution parent tail acc after next trees solutions
        refine ⟨last,?_,lastPost.1,lastPost.2.1,beforeTrees,beforeSolutions,result.trans outputEq⟩
        simpa only [Nat.add_sub_of_le clock] using padded
  exact solve (Forest.nodes ps) ps acc r rfl bounded size code reserve

set_option maxHeartbeats 4000000 in
theorem runs_loop (P : WordProgram K Q) (agenda output : Fin (K+1)) (L S T : Nat)
    (body : BodyCorrect P agenda output L S T) (ps : List Problem) (acc : List Bool) (r : RegisterFile K)
    (bounded : Forest.Bounded L ps) (size : WordBound S r) (code : Code agenda output ps acc r)
    (reserve : acc.length+Forest.codeSize ps≤S) :
    (program P agenda).Runs (2*L*(T+3)+2) r (Result agenda output ps acc S) := by
  obtain ⟨last,exec,result⟩ := eval_loop P agenda output L S T body ps acc r bounded size code reserve
  have run : (program P agenda).Runs (Forest.nodes ps*(T+3)+2) r (Result agenda output ps acc S) := ⟨last,exec,result⟩
  exact run.mono (Nat.add_le_add_right (Nat.mul_le_mul_right (T+3) (Forest.nodes_bound L ps bounded)) 2)

end QuartetApprox.MinCut.Word.DepthFirst
