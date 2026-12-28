module
public import QuartetApprox.MinCutWordPartitionFilterCheck
@[expose] public section
namespace QuartetApprox.MinCut.Word.PartitionFilter
open WordProgram

def emitCopySlots : Fin 3 → Fin 21 := ![4,17,18]
def emitSlots : Fin 3 → Fin 21 := ![17,19,20]
theorem emitCopySlots_injective : Function.Injective emitCopySlots := by decide
theorem emitSlots_injective : Function.Injective emitSlots := by decide

def emit := sequence (copyProgram emitCopySlots) (PartitionEmit.program emitSlots)

theorem emit_runs (vs : List Nat) (q : Request Nat) (tail : List (Request Nat))
    (acc : List Bool) (S : Nat) (r : RegisterFile 20) (base : Base vs q tail acc S r)
    (room : (encodeWord (TreeWordLocalInput.requestWord q)).length+acc.length≤S) :
    emit.Runs (40*(S+1)) r (Base vs q tail ((encodeWord (TreeWordLocalInput.requestWord q)).reverse++acc) S) := by
  let copied := copyRegisters emitCopySlots r
  have hc := copyProgram_eval emitCopySlots emitCopySlots_injective r
  have bc : WordBound S copied := AugmentMatrix.copy_bound emitCopySlots r S base.2.2.2.2.2
  have qword : copied 17=(TreeWordLocalInput.requestWord q).reverse := (copyRegisters_target emitCopySlots r).trans base.2.2.1
  have accword : copied 20=acc := (copyRegisters_frame emitCopySlots r 20 (by decide) (by decide)).trans base.2.2.2.2.1
  obtain ⟨last,he,hp⟩ := PartitionEmit.program_runs emitSlots emitSlots_injective (TreeWordLocalInput.requestWord q)
    acc S copied bc qword accword room
  have readonly (j : Fin 21) (h17 : j≠17) (h18 : j≠18) (h19 : j≠19) (h20 : j≠20) : last.registers j=r j := by
    rw [hp.1]
    exact (PartitionEmit.output_frame emitSlots _ _ copied j h17 h19 h20).trans
      (copyRegisters_frame emitCopySlots r j h17 h18)
  have result : Base vs q tail ((encodeWord (TreeWordLocalInput.requestWord q)).reverse++acc) S last.registers := by
    refine ⟨(readonly 0 (by decide) (by decide) (by decide) (by decide)).trans base.1,
      (readonly 3 (by decide) (by decide) (by decide) (by decide)).trans base.2.1,
      (readonly 4 (by decide) (by decide) (by decide) (by decide)).trans base.2.2.1,?_,?_,hp.2⟩
    · intro i
      have h17 : querySlot i≠17 := by simp [querySlot,Fin.ext_iff]; omega
      have h18 : querySlot i≠18 := by simp [querySlot,Fin.ext_iff]; omega
      have h19 : querySlot i≠19 := by simp [querySlot,Fin.ext_iff]; omega
      have h20 : querySlot i≠20 := by simp [querySlot,Fin.ext_iff]; omega
      exact (readonly _ h17 h18 h19 h20).trans (base.2.2.2.1 i)
    · simp [hp.1,PartitionEmit.output,emitSlots]
  have hall := sequence_eval (copyProgram emitCopySlots) (PartitionEmit.program emitSlots) _ _ _ _ _ hc he
  have whole : emit.Runs ((r 17).length+(r 18).length+7*(r 4).length+10+12*(S+1)+1) r
      (Base vs q tail ((encodeWord (TreeWordLocalInput.requestWord q)).reverse++acc) S) := by
    refine ⟨last.mapState .second,?_,result⟩
    simpa only [emit,WordProgram.sequence,emitCopySlots,Matrix.cons_val,WordConfig.mapState] using hall
  exact whole.mono (by have h17 := base.2.2.2.2.2 17; have h18 := base.2.2.2.2.2 18; have h4 := base.2.2.2.2.2 4; omega)

end QuartetApprox.MinCut.Word.PartitionFilter
