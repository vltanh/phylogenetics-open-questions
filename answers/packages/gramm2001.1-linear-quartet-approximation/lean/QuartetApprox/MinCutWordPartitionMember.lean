module
public import QuartetApprox.MinCutWordPartitionMemberLoop
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionMember
open WordProgram

/-- Actual membership by scanning the saved serialized Nat label array.
The unary result counts matching labels and is nonempty exactly for a
member. The saved source/query and all outside caller words survive. -/
theorem program_runs (xs : List Nat) (a S : Nat) (r : RegisterFile 8) (small : WordBound S r)
    (source : r 0=Capacity.verticesWord xs) (query : r 1=List.replicate a true) :
    program.Runs (150*(S+1)^2) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=List.replicate (hitCount a xs) true ∧ final 3=[] ∧ Clean final ∧ WordBound S final) := by
  let r1 := Function.update r (2 : Fin 9) []
  let r2 := Function.update r1 (5 : Fin 9) []
  let r3 := Function.update r2 (6 : Fin 9) []
  let r4 := Function.update r3 (7 : Fin 9) []
  let r5 := copyRegisters copySlots r4
  have h1 := eval_clearProgram (2 : Fin 9) r
  have h2 := eval_clearProgram (5 : Fin 9) r1
  have h3 := eval_clearProgram (6 : Fin 9) r2
  have h4 := eval_clearProgram (7 : Fin 9) r3
  have h5 := copyProgram_eval copySlots copySlots_injective r4
  have b1 : WordBound S r1 := small.update _ _ _ [] (by simp)
  have b2 : WordBound S r2 := b1.update _ _ _ [] (by simp)
  have b3 : WordBound S r3 := b2.update _ _ _ [] (by simp)
  have b4 : WordBound S r4 := b3.update _ _ _ [] (by simp)
  have b5 : WordBound S r5 := AugmentMatrix.copy_bound copySlots r4 S b4
  have saved0 : r5 0=r 0 := by simp [r5,copyRegisters,copySlots,r4,r3,r2,r1,Function.update]
  have saved1 : r5 1=r 1 := by simp [r5,copyRegisters,copySlots,r4,r3,r2,r1,Function.update]
  have startHit : r5 2=List.replicate 0 true := by simp [r5,copyRegisters,copySlots,r4,r3,r2,r1,Function.update]
  have stream : r5 3=Capacity.verticesWord xs := by
    simpa [r5,copyRegisters,copySlots,r4,r3,r2,r1,Function.update] using source
  have clean : Clean r5 := by simp [Clean,r5,copyRegisters,copySlots,r4,r3,r2,r1,Function.update]
  have nS : xs.length≤S := by
    have h := encodeWords_length_ge (xs.map (fun x => List.replicate x true))
    have hsource := small 0
    rw [source] at hsource
    simpa only [Capacity.verticesWord,List.length_map] using h.trans hsource
  obtain ⟨final,hloop,hp⟩ := loop_runs xs a 0 S r5 b5 (saved1.trans query) startHit stream clean (by simpa using nS)
  have h56 := sequence_eval (copyProgram copySlots) loopProgram _ _ _ _ _ h5 hloop
  have h456 := sequence_eval (clearProgram (7 : Fin 9)) _ _ _ _ _ _ h4 h56
  have h3456 := sequence_eval (clearProgram (6 : Fin 9)) _ _ _ _ _ _ h3 h456
  have h23456 := sequence_eval (clearProgram (5 : Fin 9)) _ _ _ _ _ _ h2 h3456
  have hall := sequence_eval (clearProgram (2 : Fin 9)) _ _ _ _ _ _ h1 h23456
  let budget := (r 2).length+2+((r1 5).length+2+((r2 6).length+2+((r3 7).length+2+
    ((r4 3).length+(r4 8).length+7*(r4 0).length+10+(100*(S+1)*xs.length+2)+1)+1)+1)+1)+1
  have hr : program.Runs budget r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=List.replicate (hitCount a xs) true ∧ final 3=[] ∧ Clean final ∧ WordBound S final) := by
    refine ⟨final.mapState (fun q => SequenceState.second (SequenceState.second (SequenceState.second
      (SequenceState.second (SequenceState.second q))))),?_,hp.1.trans saved0,hp.2.1.trans saved1,?_,hp.2.2.2.1,hp.2.2.2.2.1,hp.2.2.2.2.2⟩
    · simpa only [program,budget,WordProgram.sequence,WordConfig.mapState,copySlots,Matrix.cons_val,clearProgram] using hall
    · simpa only [Nat.zero_add,WordConfig.mapState] using hp.2.2.1
  apply hr.mono
  have h02 := small 2
  have h15 : (r1 5).length≤S := b1 5
  have h26 : (r2 6).length≤S := b2 6
  have h37 : (r3 7).length≤S := b3 7
  have h43 := b4 3
  have h48 := b4 8
  have h40 := b4 0
  have product := Nat.mul_le_mul_left (100*(S+1)) nS
  dsimp only [budget]
  nlinarith

theorem program_runs_saved {K : Nat} (slot : Fin 9 → Fin (K+1)) (hi : Function.Injective slot)
    (xs : List Nat) (a S : Nat) (r : RegisterFile K) (small : ∀ i : Fin 9,(r (slot i)).length≤S)
    (source : r (slot 0)=Capacity.verticesWord xs) (query : r (slot 1)=List.replicate a true) :
    (program.mapRegisters slot).Runs (150*(S+1)^2) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=r (slot 1) ∧ final (slot 2)=List.replicate (hitCount a xs) true ∧ final (slot 3)=[] ∧
      (∀ i : Fin 9,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 8 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs xs a S localFile small source query
  have hp := eval_mapRegisters program slot hi r (150*(S+1)^2) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.PartitionMember
