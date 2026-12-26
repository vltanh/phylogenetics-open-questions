module
public import QuartetApprox.MinCutWordInitializeRepeat
@[expose] public section
namespace QuartetApprox.MinCut.Word.InitializeRepeat
open WordProgram

/-- Construct a repeated encoded array from a saved reversed word and
saved unary length. Neither the array nor a constructor oracle is supplied. -/
theorem program_runs (n S : Nat) (word : List Bool) (r : RegisterFile 6)
    (small : WordBound S r) (source : r 0=word.reverse) (count : r 1=List.replicate n true)
    (arraySize : (encodeWords (List.replicate n word)).length≤S) :
    program.Runs (40*(S+1)^2) r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=encodeWords (List.replicate n word) ∧ WordBound S final) := by
  let r1 := Function.update r (2 : Fin 7) []
  let r2 := copyRegisters counterSlots r1
  have hclear := eval_clearProgram (2 : Fin 7) r
  have hcopy := copyProgram_eval counterSlots counterSlots_injective r1
  have b1 : WordBound S r1 := WordBound.update S r small 2 [] (by simp)
  have b2 : WordBound S r2 := AugmentMatrix.copy_bound counterSlots r1 S b1
  have h0 : r2 0=word.reverse := by simpa [r2,copyRegisters,counterSlots,r1,Function.update] using source
  have h1 : r2 1=List.replicate n true := by simpa [r2,copyRegisters,counterSlots,r1,Function.update] using count
  have h2 : r2 2=[] := by simp [r2,copyRegisters,counterSlots,r1,Function.update]
  have h5 : r2 5=List.replicate n true := by simpa [r2,copyRegisters,counterSlots,r1,Function.update] using count
  have start : Invariant n S word n r2 := ⟨h0,h1,b2,0,by omega,by simpa using h2⟩
  have wordSize : word.length≤S := by simpa only [source,List.length_reverse] using small 0
  obtain ⟨final,hfinal,hcounter,hloop⟩ := loop_eval n S word wordSize arraySize r2 start h5
  have hbody := sequence_eval (copyProgram counterSlots) loop _ _ _ _ _ hcopy hloop
  have hall := sequence_eval (clearProgram (2 : Fin 7)) (sequence (copyProgram counterSlots) loop) _ _ _ _ _ hclear hbody
  obtain ⟨processed,hprocessed,hacc⟩ := hfinal.2.2.2
  have hp : processed=n := by omega
  subst processed
  let budget := (r 2).length+2+((r1 5).length+(r1 6).length+7*(r1 1).length+10+
    (n*(20*(S+1)+2)+2)+1)+1
  have hr : program.Runs budget r (fun final => final 0=r 0 ∧ final 1=r 1 ∧
      final 2=encodeWords (List.replicate n word) ∧ WordBound S final) := by
    refine ⟨⟨.second (.second .halt),final⟩,?_,hfinal.1.trans source.symm,hfinal.2.1.trans count.symm,hacc,hfinal.2.2.1⟩
    simpa only [program,budget,WordProgram.sequence,WordConfig.mapState,counterSlots,Matrix.cons_val,clearProgram] using hall
  apply hr.mono
  have nS : n≤S := by simpa only [count,List.length_replicate] using small 1
  have h2 := small 2
  have h5 := b1 5
  have h6 := b1 6
  have h1 := b1 1
  have prod := Nat.mul_le_mul_right (20*(S+1)+2) nS
  dsimp only [budget]
  nlinarith

theorem program_runs_saved {K : Nat} (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (n S : Nat) (word : List Bool) (r : RegisterFile K) (small : ∀ i : Fin 7,(r (slot i)).length≤S)
    (source : r (slot 0)=word.reverse) (count : r (slot 1)=List.replicate n true)
    (arraySize : (encodeWords (List.replicate n word)).length≤S) :
    (program.mapRegisters slot).Runs (40*(S+1)^2) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=r (slot 1) ∧ final (slot 2)=encodeWords (List.replicate n word) ∧
      (∀ i : Fin 7,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 6 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs n S word localFile small source count arraySize
  have hp := eval_mapRegisters program slot hi r (40*(S+1)^2) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

theorem framed_bound {K L : Nat} (slot : Fin (K+1) → Fin (L+1)) (r final : RegisterFile L) (S : Nat)
    (old : WordBound S r) (inside : ∀ i,(final (slot i)).length≤S)
    (frame : ∀ j,(¬∃ i,slot i=j) → final j=r j) : WordBound S final := by
  intro j
  by_cases hj : ∃ i,slot i=j
  · obtain ⟨i,rfl⟩ := hj
    exact inside i
  · rw [frame j hj]
    exact old j

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.InitializeRepeat
