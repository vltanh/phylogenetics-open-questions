module
public import QuartetApprox.MinCutWordCapacityDecode
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityParse
open WordProgram

def outerSlots : Fin 2 → Fin 16 := ![4,5]
def reverseSlots : Fin 2 → Fin 16 := ![5,15]
def decodeSlots : Fin 5 → Fin 16 := ![15,6,7,8,9]
theorem outerSlots_injective : Function.Injective outerSlots := by decide
theorem reverseSlots_injective : Function.Injective reverseSlots := by decide
theorem decodeSlots_injective : Function.Injective decodeSlots := by decide
def decoder := CapacityDecode.program.mapRegisters decodeSlots
def program := sequence (AugmentRead.program outerSlots) (sequence (clearProgram (15 : Fin 16))
  (sequence (addProgram reverseSlots) decoder))
def writes : Finset (Fin 16) := {4,5,6,7,8,9,15}

theorem program_runs (q : Request Nat) (qs : List (Request Nat)) (S : Nat) (r : RegisterFile 15)
    (small : WordBound S r) (source : r 4=Capacity.requestsWord (q::qs)) :
    program.Runs (40*(S+1)) r (fun final => final 4=Capacity.requestsWord qs ∧
      final 6=List.replicate q.close₁ true ∧ final 7=List.replicate q.close₂ true ∧
      final 8=List.replicate q.far true ∧ final 9=List.replicate q.weight true ∧
      StreamFrame writes final r ∧ WordBound S final) := by
  let word := TreeWordLocalInput.requestWord q
  have input : r (outerSlots 0)=encodeWord word++Capacity.requestsWord qs := by
    simpa [outerSlots,Capacity.requestsWord,word] using source
  obtain ⟨first,hfirst,hp⟩ := AugmentRead.read_runs outerSlots outerSlots_injective word (Capacity.requestsWord qs) r S small input
  let cleared := Function.update first.registers (15 : Fin 16) []
  have hclear := eval_clearProgram (15 : Fin 16) first.registers
  have b2 : WordBound S cleared := WordBound.update S _ hp.2.2.2 15 [] (by simp)
  have head : cleared 5=word.reverse := by simpa [cleared,outerSlots] using hp.2.1
  let moved := moveRegisters reverseSlots word.reverse [] cleared
  have hmove := eval_move reverseSlots reverseSlots_injective word.reverse [] cleared head (Function.update_self _ _ _)
  have wordSize : word.length≤S := by
    have h := hp.2.2.2 5
    have he : first.registers 5=word.reverse := hp.2.1
    rw [he,List.length_reverse] at h
    exact h
  have b3 : WordBound S moved := by
    dsimp only [moved,moveRegisters]
    exact (b2.update _ _ _ [] (by simp)).update _ _ _ _ (by simpa using wordSize)
  have decoded : moved (decodeSlots 0)=word := by simp [moved,moveRegisters,reverseSlots,decodeSlots]
  obtain ⟨last,hlast,hq⟩ := CapacityDecode.program_runs_saved decodeSlots decodeSlots_injective q S moved
    (fun i => b3 (decodeSlots i)) decoded
  have b4 := InitializeRepeat.framed_bound decodeSlots moved last.registers S b3 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2
  have hlast := sequence_eval (addProgram reverseSlots) decoder _ _ _ _ _ hmove hlast
  have hmiddle := sequence_eval (clearProgram (15 : Fin 16)) (sequence (addProgram reverseSlots) decoder) _ _ _ _ _ hclear hlast
  have hall := sequence_eval (AugmentRead.program outerSlots) _ _ _ _ _ _ hfirst hmiddle
  have hr : program.Runs (5*(S+1)+((first.registers 15).length+2+(2*word.reverse.length+2+25*(S+1)+1)+1)+1) r
      (fun final => final 4=Capacity.requestsWord qs ∧ final 6=List.replicate q.close₁ true ∧
        final 7=List.replicate q.close₂ true ∧ final 8=List.replicate q.far true ∧ final 9=List.replicate q.weight true ∧
        StreamFrame writes final r ∧ WordBound S final) := by
    refine ⟨last.mapState (fun q => SequenceState.second (SequenceState.second (SequenceState.second q))),?_,?_,hq.2.1,hq.2.2.1,hq.2.2.2.1,hq.2.2.2.2.1,?_,b4⟩
    · simpa only [program,decoder,WordProgram.sequence,WordConfig.mapState] using hall
    · exact (hq.2.2.2.2.2.2 4 (by decide)).trans (by
        simpa [moved,moveRegisters,reverseSlots,cleared,outerSlots] using hp.1)
    · intro j hj
      have hn : j≠4 ∧ j≠5 ∧ j≠6 ∧ j≠7 ∧ j≠8 ∧ j≠9 ∧ j≠15 := by
        simpa only [writes,Finset.mem_insert,Finset.mem_singleton,not_or] using hj
      have outside : ¬∃ i,decodeSlots i=j := by
        rintro ⟨i,hi⟩
        fin_cases i <;> simp_all [decodeSlots]
      exact (hq.2.2.2.2.2.2 j outside).trans (by
        simpa [moved,moveRegisters,reverseSlots,cleared,Function.update,hn.2.1,hn.2.2.2.2.2.2] using hp.2.2.1 j hn.1 hn.2.1)
  exact hr.mono (by have h15 := hp.2.2.2 15; simp only [List.length_reverse]; omega)

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.CapacityParse
