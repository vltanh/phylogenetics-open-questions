module
public import QuartetApprox.MinCutWordPartitionVertexLoop
public import QuartetApprox.MinCutWordPartitionOps
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionVertex
open WordProgram

def vsCopy : Fin 3 → Fin 11 := ![0,4,8]
def pathsCopy : Fin 3 → Fin 11 := ![1,5,8]
def loopSlots : Fin 7 → Fin 11 := ![4,5,6,7,8,9,10]
def leftMove : Fin 2 → Fin 11 := ![9,2]
def rightMove : Fin 2 → Fin 11 := ![10,3]
theorem vsCopy_injective : Function.Injective vsCopy := by decide
theorem pathsCopy_injective : Function.Injective pathsCopy := by decide
theorem loopSlots_injective : Function.Injective loopSlots := by decide
theorem leftMove_injective : Function.Injective leftMove := by decide
theorem rightMove_injective : Function.Injective rightMove := by decide

def finish := sequence (clearProgram (2 : Fin 11)) (sequence (addProgram leftMove)
  (sequence (clearProgram (3 : Fin 11)) (addProgram rightMove)))
def program := sequence (clearProgram (9 : Fin 11)) (sequence (clearProgram (10 : Fin 11))
  (sequence (copyProgram vsCopy) (sequence (copyProgram pathsCopy)
    (sequence (loopProgram.mapRegisters loopSlots) finish))))

theorem finish_runs (left right : List Bool) (S : Nat) (r : RegisterFile 10) (small : WordBound S r)
    (hl : r 9=left.reverse) (hr : r 10=right.reverse) :
    finish.Runs (12*(S+1)) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=left ∧ final 3=right ∧ WordBound S final) := by
  let r1 := Function.update r (2 : Fin 11) []
  let r2 := moveRegisters leftMove left.reverse [] r1
  let r3 := Function.update r2 (3 : Fin 11) []
  let r4 := moveRegisters rightMove right.reverse [] r3
  have h1 := eval_clearProgram (2 : Fin 11) r
  have b1 : WordBound S r1 := small.update _ _ _ [] (by simp)
  have h2 := eval_move leftMove leftMove_injective left.reverse [] r1 (by simpa [r1,leftMove] using hl) (by simp [r1,leftMove])
  have b2 : WordBound S r2 := (b1.update _ _ _ [] (by simp)).update _ _ _ _ (by have := small 9; simpa [hl] using this)
  have h3 := eval_clearProgram (3 : Fin 11) r2
  have b3 : WordBound S r3 := b2.update _ _ _ [] (by simp)
  have h4 := eval_move rightMove rightMove_injective right.reverse [] r3 (by simpa [r3,r2,moveRegisters,rightMove,leftMove,r1] using hr)
    (by simp [r3,rightMove])
  have b4 : WordBound S r4 := (b3.update _ _ _ [] (by simp)).update _ _ _ _ (by have := small 10; simpa [hr] using this)
  have hall := sequence_eval (clearProgram (2 : Fin 11)) _ _ _ _ _ _ h1
    (sequence_eval (addProgram leftMove) _ _ _ _ _ _ h2
      (sequence_eval (clearProgram (3 : Fin 11)) (addProgram rightMove) _ _ _ _ _ h3 h4))
  have whole : finish.Runs ((r 2).length+2+(2*left.reverse.length+2+((r2 3).length+2+(2*right.reverse.length+2)+1)+1)+1) r
      (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=left ∧ final 3=right ∧ WordBound S final) := by
    refine ⟨⟨.second (.second (.second .halt)),r4⟩,?_,?_,?_,?_,?_,b4⟩
    · simpa only [finish,WordProgram.sequence,WordConfig.mapState,clearProgram] using hall
    all_goals simp [r4,moveRegisters,rightMove,r3,r2,leftMove,r1]
  apply whole.mono
  have a := small 2
  have b : (r2 3).length≤S := b2 3
  have c := small 9
  have d := small 10
  simp only [hl,hr,List.length_reverse] at c d
  simp only [List.length_reverse]
  omega

theorem program_runs (vs : List Nat) (paths : List (List Bool)) (S : Nat) (r : RegisterFile 10)
    (small : WordBound S r) (source : r 0=Capacity.verticesWord vs) (pathSource : r 1=encodeWords paths)
    (lengths : paths.length=vs.length) :
    program.Runs (100*(S+1)^2) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=Capacity.verticesWord (Partition.selectVertices true vs paths) ∧
      final 3=Capacity.verticesWord (Partition.selectVertices false vs paths) ∧ WordBound S final) := by
  let r1 := Function.update r (9 : Fin 11) []
  let r2 := Function.update r1 (10 : Fin 11) []
  let r3 := copyRegisters vsCopy r2
  let r4 := copyRegisters pathsCopy r3
  have h1 := eval_clearProgram (9 : Fin 11) r
  have h2 := eval_clearProgram (10 : Fin 11) r1
  have h3 := copyProgram_eval vsCopy vsCopy_injective r2
  have h4 := copyProgram_eval pathsCopy pathsCopy_injective r3
  have b1 : WordBound S r1 := small.update _ _ _ [] (by simp)
  have b2 : WordBound S r2 := b1.update _ _ _ [] (by simp)
  have b3 : WordBound S r3 := AugmentMatrix.copy_bound vsCopy r2 S b2
  have b4 : WordBound S r4 := AugmentMatrix.copy_bound pathsCopy r3 S b3
  have setup0 : r4 (loopSlots 0)=Capacity.verticesWord vs := by simpa [r4,r3,r2,r1,copyRegisters,vsCopy,pathsCopy,loopSlots] using source
  have setup1 : r4 (loopSlots 1)=encodeWords paths := by simpa [r4,r3,r2,r1,copyRegisters,vsCopy,pathsCopy,loopSlots] using pathSource
  have setup5 : r4 (loopSlots 5)=[] := by simp [r4,r3,r2,r1,copyRegisters,vsCopy,pathsCopy,loopSlots]
  have setup6 : r4 (loopSlots 6)=[] := by simp [r4,r3,r2,r1,copyRegisters,vsCopy,pathsCopy,loopSlots]
  have vsSize : (Capacity.verticesWord vs).length≤S := by simpa only [source] using small 0
  obtain ⟨r5,h5,p5⟩ := loop_runs_saved loopSlots loopSlots_injective vs paths [] [] S r4 (fun i => b4 (loopSlots i))
    setup0 setup1 lengths setup5 setup6 (by simpa using vsSize) (by simpa using vsSize)
  have b5 : WordBound S r5.registers := InitializeRepeat.framed_bound loopSlots r4 r5.registers S b4 p5.2.2.2.2.1 p5.2.2.2.2.2
  obtain ⟨last,h6,p6⟩ := finish_runs (Capacity.verticesWord (Partition.selectVertices true vs paths))
    (Capacity.verticesWord (Partition.selectVertices false vs paths)) S r5.registers b5 (by simpa [loopSlots] using p5.2.2.1)
    (by simpa [loopSlots] using p5.2.2.2.1)
  have saved0 : r5.registers 0=r 0 := by
    have h := p5.2.2.2.2.2 0 (by decide)
    simpa [h,r4,r3,r2,r1,copyRegisters,vsCopy,pathsCopy] using h
  have saved1 : r5.registers 1=r 1 := by
    have h := p5.2.2.2.2.2 1 (by decide)
    simpa [h,r4,r3,r2,r1,copyRegisters,vsCopy,pathsCopy] using h
  have hall := sequence_eval (clearProgram (9 : Fin 11)) _ _ _ _ _ _ h1
    (sequence_eval (clearProgram (10 : Fin 11)) _ _ _ _ _ _ h2
      (sequence_eval (copyProgram vsCopy) _ _ _ _ _ _ h3
        (sequence_eval (copyProgram pathsCopy) _ _ _ _ _ _ h4
          (sequence_eval (loopProgram.mapRegisters loopSlots) finish _ _ _ _ _ h5 h6))))
  let budget := (r 9).length+2+((r1 10).length+2+((r2 4).length+(r2 8).length+7*(r2 0).length+10+
    ((r3 5).length+(r3 8).length+7*(r3 1).length+10+(40*(S+1)*vs.length+2+12*(S+1)+1)+1)+1)+1)+1
  have whole : program.Runs budget r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=Capacity.verticesWord (Partition.selectVertices true vs paths) ∧
      final 3=Capacity.verticesWord (Partition.selectVertices false vs paths) ∧ WordBound S final) := by
    refine ⟨last.mapState (fun q => .second (.second (.second (.second (.second q))))),?_,p6.1.trans saved0,p6.2.1.trans saved1,p6.2.2.1,p6.2.2.2.1,p6.2.2.2.2⟩
    simpa only [program,budget,WordProgram.sequence,WordConfig.mapState,vsCopy,pathsCopy,Matrix.cons_val,clearProgram] using hall
  apply whole.mono
  have nS : vs.length≤S := by
    have h := encodeWords_length_ge (vs.map (fun x => List.replicate x true))
    simpa only [Capacity.verticesWord,List.length_map] using h.trans vsSize
  have a := small 9
  have b : (r1 10).length≤S := b1 10
  have c : (r2 4).length≤S := b2 4
  have d : (r2 8).length≤S := b2 8
  have f : (r2 0).length≤S := b2 0
  have g : (r3 5).length≤S := b3 5
  have h : (r3 8).length≤S := b3 8
  have j : (r3 1).length≤S := b3 1
  have hn := Nat.mul_le_mul_left (40*(S+1)) nS
  dsimp only [budget]
  nlinarith

end QuartetApprox.MinCut.Word.PartitionVertex
