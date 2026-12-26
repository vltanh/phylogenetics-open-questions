module
public import QuartetApprox.MinCutWordCapacityScalarDefs
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityScalar
open WordProgram
set_option maxRecDepth 4000

/-- Compute one exact weighted capacity directly from the saved serialized
requests, using actual request decoding and both close-pair orientations. -/
theorem program_runs (qs : List (Request Nat)) (S a b : Nat) (r : RegisterFile 15) (small : WordBound S r)
    (ha : r 0=List.replicate a true) (hb : r 1=List.replicate b true)
    (source : r 2=Capacity.requestsWord qs) (weight : 2*(qs.map Request.weight).sum≤S) :
    program.Runs (300*(S+1)^2) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧
      final 3=List.replicate (Flow.requestCapacity qs a b) true ∧ final 4=[] ∧ WordBound S final) := by
  let r1 := Function.update r (3 : Fin 16) []
  let r2 := copyRegisters copySlots r1
  have hclear := eval_clearProgram (3 : Fin 16) r
  have hcopy := copyProgram_eval copySlots copySlots_injective r1
  have b1 : WordBound S r1 := WordBound.update S r small 3 [] (by simp)
  have b2 := AugmentMatrix.copy_bound copySlots r1 S b1
  have r20 : r2 0=r 0 := by simp [r2,copyRegisters,copySlots,r1,Function.update]
  have r21 : r2 1=r 1 := by simp [r2,copyRegisters,copySlots,r1,Function.update]
  have r22 : r2 2=r 2 := by simp [r2,copyRegisters,copySlots,r1,Function.update]
  have r23 : r2 3=List.replicate 0 true := by simp [r2,copyRegisters,copySlots,r1,Function.update]
  have r24 : r2 4=Capacity.requestsWord qs := by simpa [r2,copyRegisters,copySlots,r1,Function.update] using source
  obtain ⟨final,hloop,hp⟩ := loop_runs qs S a b 0 r2 b2 (r20.trans ha) (r21.trans hb) r23 r24 (by simpa using weight)
  have hlast := sequence_eval (copyProgram copySlots) loopProgram _ _ _ _ _ hcopy hloop
  have hall := sequence_eval (clearProgram (3 : Fin 16)) (sequence (copyProgram copySlots) loopProgram) _ _ _ _ _ hclear hlast
  let budget := (r 3).length+2+((r1 4).length+(r1 14).length+7*(r1 2).length+10+
    (230*(S+1)*qs.length+2)+1)+1
  have hr : program.Runs budget r (fun final => final 0=r 0 ∧ final 1=r 1 ∧ final 2=r 2 ∧
      final 3=List.replicate (Flow.requestCapacity qs a b) true ∧ final 4=[] ∧ WordBound S final) := by
    refine ⟨final.mapState (fun q => SequenceState.second (SequenceState.second q)),?_,hp.1.trans r20,hp.2.1.trans r21,hp.2.2.1.trans r22,?_,hp.2.2.2.2.1,hp.2.2.2.2.2⟩
    · simpa only [program,budget,WordProgram.sequence,WordConfig.mapState,copySlots,Matrix.cons_val,clearProgram] using hall
    · simpa only [Nat.zero_add,WordConfig.mapState] using hp.2.2.2.1
  apply hr.mono
  have qS : qs.length≤S := by
    have hl := encodeWords_length_ge (qs.map TreeWordLocalInput.requestWord)
    have hs := small 2
    rw [source] at hs
    simp only [List.length_map] at hl
    exact hl.trans hs
  have h3 := small 3
  have h4 := b1 4
  have h14 := b1 14
  have h2 := b1 2
  have prod := Nat.mul_le_mul_left (230*(S+1)) qS
  dsimp only [budget]
  nlinarith

theorem program_runs_saved {K : Nat} (slot : Fin 16 → Fin (K+1)) (hi : Function.Injective slot)
    (qs : List (Request Nat)) (S a b : Nat) (r : RegisterFile K)
    (small : ∀ i : Fin 16,(r (slot i)).length≤S)
    (ha : r (slot 0)=List.replicate a true) (hb : r (slot 1)=List.replicate b true)
    (source : r (slot 2)=Capacity.requestsWord qs) (weight : 2*(qs.map Request.weight).sum≤S) :
    (program.mapRegisters slot).Runs (300*(S+1)^2) r (fun final =>
      final (slot 0)=r (slot 0) ∧ final (slot 1)=r (slot 1) ∧ final (slot 2)=r (slot 2) ∧
      final (slot 3)=List.replicate (Flow.requestCapacity qs a b) true ∧ final (slot 4)=[] ∧
      (∀ i : Fin 16,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 15 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs qs S a b localFile small ha hb source weight
  have hp := eval_mapRegisters program slot hi r (300*(S+1)^2) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.CapacityScalar
