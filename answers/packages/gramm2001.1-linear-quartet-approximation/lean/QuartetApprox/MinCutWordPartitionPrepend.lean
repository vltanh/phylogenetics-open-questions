module
public import QuartetApprox.MinCutWordPartitionOps
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionPrepend
open WordProgram

def copySlots : Fin 3 → Fin 5 := ![0,2,4]
def moveSlots : Fin 2 → Fin 5 := ![2,3]
def writeSlots : Fin 2 → Fin 5 := ![3,1]
theorem copySlots_injective : Function.Injective copySlots := by decide
theorem moveSlots_injective : Function.Injective moveSlots := by decide
theorem writeSlots_injective : Function.Injective writeSlots := by decide

def program := sequence (copyProgram copySlots) (sequence (clearProgram (3 : Fin 5))
  (sequence (addProgram moveSlots) (prependProgram writeSlots)))

theorem program_runs (word tail : List Bool) (S : Nat) (r : RegisterFile 4) (small : WordBound S r)
    (source : r 0=word) (dest : r 1=tail) (room : (encodeWord word).length+tail.length≤S) :
    program.Runs (25*(S+1)) r (fun final => final 0=r 0 ∧ final 1=encodeWord word++tail ∧
      final 2=[] ∧ final 3=[] ∧ final 4=[] ∧ WordBound S final) := by
  let r1 := copyRegisters copySlots r
  let r2 := Function.update r1 (3 : Fin 5) []
  let r3 := moveRegisters moveSlots word [] r2
  let r4 := prepended writeSlots word tail r3
  have h1 := copyProgram_eval copySlots copySlots_injective r
  have b1 : WordBound S r1 := AugmentMatrix.copy_bound copySlots r S small
  have h2 := eval_clearProgram (3 : Fin 5) r1
  have b2 : WordBound S r2 := b1.update _ _ _ [] (by simp)
  have h3 := eval_move moveSlots moveSlots_injective word [] r2
    (by simpa [r2,r1,copyRegisters,copySlots,moveSlots] using source) (by simp [r2,moveSlots])
  have b3 : WordBound S r3 := (b2.update _ _ _ [] (by simp)).update _ _ _ _ (by
    have := small 0; simpa [source] using this)
  have h4 := eval_prepend writeSlots writeSlots_injective word tail r3
    (by simp [r3,moveRegisters,moveSlots,writeSlots])
    (by simpa [r3,moveRegisters,moveSlots,writeSlots,r2,r1,copyRegisters,copySlots] using dest)
  have b4 : WordBound S r4 := (b3.update _ _ _ [] (by simp)).update _ _ _ _ (by simpa using room)
  have hall := sequence_eval (copyProgram copySlots) _ _ _ _ _ _ h1
    (sequence_eval (clearProgram (3 : Fin 5)) _ _ _ _ _ _ h2
      (sequence_eval (addProgram moveSlots) (prependProgram writeSlots) _ _ _ _ _ h3 h4))
  have whole : program.Runs ((r 2).length+(r 4).length+7*(r 0).length+10+((r1 3).length+2+
      (2*word.length+2+(3*word.length+3)+1)+1)+1) r (fun final => final 0=r 0 ∧ final 1=encodeWord word++tail ∧
      final 2=[] ∧ final 3=[] ∧ final 4=[] ∧ WordBound S final) := by
    refine ⟨⟨.second (.second (.second .halt)),r4⟩,?_,?_,?_,?_,?_,?_,b4⟩
    · simpa only [program,WordProgram.sequence,WordConfig.mapState,copySlots,Matrix.cons_val,clearProgram] using hall
    all_goals simp [r4,prepended,writeSlots,r3,moveRegisters,moveSlots,r2,r1,copyRegisters,copySlots]
  apply whole.mono
  have a := small 2
  have b := small 4
  have c := small 0
  have d : (r1 3).length≤S := b1 3
  have w : word.length≤S := by simpa only [source] using c
  omega

theorem program_runs_saved {K : Nat} (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (word tail : List Bool) (S : Nat) (r : RegisterFile K) (small : ∀ i : Fin 5,(r (slot i)).length≤S)
    (source : r (slot 0)=word) (dest : r (slot 1)=tail) (room : (encodeWord word).length+tail.length≤S) :
    (program.mapRegisters slot).Runs (25*(S+1)) r (fun final => final (slot 0)=r (slot 0) ∧
      final (slot 1)=encodeWord word++tail ∧ (∀ i : Fin 5,(final (slot i)).length≤S) ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 4 := fun i => r (slot i)
  obtain ⟨final,he,hp⟩ := program_runs word tail S localFile small source dest room
  have hmap := eval_mapRegisters program slot hi r (25*(S+1)) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hmap
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hmap
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.1
  · intro i; simpa only [WordConfig.mapRegisters,hi.extend_apply] using hp.2.2.2.2.2 i
  · intro j hj; exact Function.extend_apply' _ _ _ hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.PartitionPrepend
