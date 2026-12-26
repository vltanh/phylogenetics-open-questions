module
public import QuartetApprox.MinCutWordPartitionFilterEmit
public import QuartetApprox.MinCutWordPartitionData
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionFilter
open WordProgram

def nextAcc (vs : List Nat) (q : Request Nat) (acc : List Bool) :=
  if Partition.withinLabels vs q then (encodeWord (TreeWordLocalInput.requestWord q)).reverse++acc else acc

def gate := test 0 (test 1 (test 2 emit))

theorem gate_runs (vs : List Nat) (q : Request Nat) (tail : List (Request Nat))
    (acc : List Bool) (S : Nat) (r : RegisterFile 20) (base : Base vs q tail acc S r)
    (room : (encodeWord (TreeWordLocalInput.requestWord q)).length+acc.length≤S) :
    gate.Runs (600*(S+1)^2) r (Base vs q tail (nextAcc vs q acc) S) := by
  let B := 150*(S+1)^2
  let E := 40*(S+1)
  let post := Base vs q tail (nextAcc vs q acc) S
  have drop (i : Fin 3) (notMem : endpoint q i∉vs) (r : RegisterFile 20) (h : Base vs q tail acc S r) : post r := by
    have hwithin : Partition.withinLabels vs q=false := by
      fin_cases i <;> simp_all [endpoint,Partition.withinLabels]
    simpa only [post,nextAcc,hwithin,Bool.false_eq_true,ite_false] using h
  have stage2 (mem0 : endpoint q 0∈vs) (mem1 : endpoint q 1∈vs)
      (r1 : RegisterFile 20) (b1 : Base vs q tail acc S r1) :
      (test 2 emit).Runs (B+E+5) r1 post := by
    apply test_runs 2 emit E (by dsimp [E]; omega) vs q tail acc S r1 b1 post
    · intro mem2 r2 b2
      have hwithin : Partition.withinLabels vs q=true := by
        simpa only [endpoint,Matrix.cons_val,Partition.withinLabels,decide_eq_true_eq] using And.intro mem0 (And.intro mem1 mem2)
      simpa only [post,nextAcc,hwithin,ite_true,E] using emit_runs vs q tail acc S r2 b2 room
    · exact drop 2
  have stage1 (mem0 : endpoint q 0∈vs) (r0 : RegisterFile 20) (b0 : Base vs q tail acc S r0) :
      (test 1 (test 2 emit)).Runs (2*B+E+10) r0 post := by
    have h := test_runs 1 (test 2 emit) (B+E+5) (by dsimp [B,E]; omega)
      vs q tail acc S r0 b0 post (fun mem1 r1 b1 => stage2 mem0 mem1 r1 b1) (drop 1)
    exact h.mono (by omega)
  have h := test_runs 0 (test 1 (test 2 emit)) (2*B+E+10) (by dsimp [B,E]; omega)
    vs q tail acc S r base post stage1 (drop 0)
  exact h.mono (by dsimp [B,E]; nlinarith [Nat.zero_le (S^2)])

end QuartetApprox.MinCut.Word.PartitionFilter
