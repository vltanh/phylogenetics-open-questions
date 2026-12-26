module
public import QuartetApprox.MinCutWordPartitionEmit
public import QuartetApprox.MinCutWordPartitionPresence
public import QuartetApprox.MinCutWordPartitionData
public import QuartetApprox.MinCutWordAugmentRead
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionVertex
open WordProgram

def vertexRead : Fin 2 → Fin 7 := ![0,2]
def pathRead : Fin 2 → Fin 7 := ![1,3]
def leftEmit : Fin 3 → Fin 7 := ![2,4,5]
def rightEmit : Fin 3 → Fin 7 := ![2,4,6]
theorem vertexRead_injective : Function.Injective vertexRead := by decide
theorem pathRead_injective : Function.Injective pathRead := by decide
theorem leftEmit_injective : Function.Injective leftEmit := by decide
theorem rightEmit_injective : Function.Injective rightEmit := by decide

def emit := PartitionPresence.program (3 : Fin 7) (PartitionEmit.program leftEmit) (PartitionEmit.program rightEmit)
def body := sequence (AugmentRead.program vertexRead) (sequence (AugmentRead.program pathRead) emit)

def nextLeft (x : Nat) (p acc : List Bool) :=
  if Partition.leftBit p then (encodeWord (List.replicate x true)).reverse++acc else acc
def nextRight (x : Nat) (p acc : List Bool) :=
  if Partition.leftBit p then acc else (encodeWord (List.replicate x true)).reverse++acc

theorem body_runs (x S : Nat) (xs : List Nat) (p rest left right : List Bool)
    (r : RegisterFile 6) (small : WordBound S r)
    (vertices : r 0=Capacity.verticesWord (x::xs)) (paths : r 1=encodeWord p++rest)
    (hl : r 5=left) (hr : r 6=right)
    (roomLeft : (encodeWord (List.replicate x true)).length+left.length≤S)
    (roomRight : (encodeWord (List.replicate x true)).length+right.length≤S) :
    body.Runs (30*(S+1)) r (fun final => final 0=Capacity.verticesWord xs ∧ final 1=rest ∧
      final 5=nextLeft x p left ∧ final 6=nextRight x p right ∧ WordBound S final) := by
  obtain ⟨r1,h1,b1⟩ := AugmentRead.read_runs vertexRead vertexRead_injective (List.replicate x true)
    (Capacity.verticesWord xs) r S small (by simpa [vertexRead,Capacity.verticesWord] using vertices)
  have paths1 : r1.registers 1=encodeWord p++rest := (b1.2.2.1 1 (by decide) (by decide)).trans paths
  obtain ⟨r2,h2,b2⟩ := AugmentRead.read_runs pathRead pathRead_injective p rest r1.registers S b1.2.2.2 paths1
  have label : r2.registers 2=(List.replicate x true).reverse :=
    (b2.2.2.1 2 (by decide) (by decide)).trans b1.2.1
  have path : r2.registers 3=p.reverse := b2.2.1
  have v0 : r2.registers 0=Capacity.verticesWord xs := (b2.2.2.1 0 (by decide) (by decide)).trans b1.1
  have l2 : r2.registers 5=left := (b2.2.2.1 5 (by decide) (by decide)).trans
    ((b1.2.2.1 5 (by decide) (by decide)).trans hl)
  have r2h : r2.registers 6=right := (b2.2.2.1 6 (by decide) (by decide)).trans
    ((b1.2.2.1 6 (by decide) (by decide)).trans hr)
  let post := fun final : RegisterFile 6 => final 0=Capacity.verticesWord xs ∧ final 1=rest ∧
    final 5=nextLeft x p left ∧ final 6=nextRight x p right ∧ WordBound S final
  have hey : r2.registers 3≠[] → (PartitionEmit.program leftEmit).Runs (12*(S+1)) r2.registers post := by
    intro present
    have pp : p≠[] := by intro pe; rw [path,pe] at present; exact present rfl
    have bit : Partition.leftBit p=true := (Partition.leftBit_true p).2 pp
    obtain ⟨last,he,hp⟩ := PartitionEmit.program_runs leftEmit leftEmit_injective (List.replicate x true) left S
      r2.registers b2.2.2.2 label l2 roomLeft
    refine ⟨last,he,?_,?_,?_,?_,hp.2⟩
    · simpa [hp.1,PartitionEmit.output,leftEmit,pathRead,Matrix.cons_val,Function.update] using v0
    · simpa [hp.1,PartitionEmit.output,leftEmit,pathRead,Matrix.cons_val,Function.update] using b2.1
    · simp [hp.1,PartitionEmit.output,leftEmit,nextLeft,bit]
    · simpa [hp.1,PartitionEmit.output,leftEmit,pathRead,Matrix.cons_val,Function.update,nextRight,bit,ite_true] using r2h
  have hen : r2.registers 3=[] → (PartitionEmit.program rightEmit).Runs (12*(S+1)) r2.registers post := by
    intro absent
    have pp : p=[] := by
      have h := congrArg List.reverse (path.symm.trans absent)
      simpa using h
    have bit : Partition.leftBit p=false := (Partition.leftBit_false p).2 pp
    obtain ⟨last,he,hp⟩ := PartitionEmit.program_runs rightEmit rightEmit_injective (List.replicate x true) right S
      r2.registers b2.2.2.2 label r2h roomRight
    refine ⟨last,he,?_,?_,?_,?_,hp.2⟩
    · simpa [hp.1,PartitionEmit.output,rightEmit,pathRead,Matrix.cons_val,Function.update] using v0
    · simpa [hp.1,PartitionEmit.output,rightEmit,pathRead,Matrix.cons_val,Function.update] using b2.1
    · simpa [hp.1,PartitionEmit.output,rightEmit,pathRead,Matrix.cons_val,Function.update,nextLeft,bit,Bool.false_eq_true,ite_false] using l2
    · simp [hp.1,PartitionEmit.output,rightEmit,nextRight,bit]
  obtain ⟨last,h3,hp⟩ := PartitionPresence.program_runs 3 _ _ (12*(S+1)) r2.registers post hey hen
  have hall := sequence_eval (AugmentRead.program vertexRead) _ _ _ _ _ _ h1
    (sequence_eval (AugmentRead.program pathRead) emit _ _ _ _ _ h2 h3)
  have whole : body.Runs (5*(S+1)+(5*(S+1)+(12*(S+1)+4)+1)+1) r post := by
    refine ⟨last.mapState (fun q => .second (.second q)),?_,hp⟩
    simpa only [body,emit,WordProgram.sequence,WordConfig.mapState] using hall
  exact whole.mono (by omega)

end QuartetApprox.MinCut.Word.PartitionVertex
