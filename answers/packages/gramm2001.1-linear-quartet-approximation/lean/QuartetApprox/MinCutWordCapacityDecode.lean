module
public import QuartetApprox.MinCutWordCapacityData
public import QuartetApprox.MinCutWordAugmentRead
@[expose] public section
namespace QuartetApprox.MinCut.Word.CapacityDecode
open WordProgram

def firstSlots : Fin 2 → Fin 5 := ![0,1]
def secondSlots : Fin 2 → Fin 5 := ![0,2]
def thirdSlots : Fin 2 → Fin 5 := ![0,3]
def fourthSlots : Fin 2 → Fin 5 := ![0,4]
theorem firstSlots_injective : Function.Injective firstSlots := by decide
theorem secondSlots_injective : Function.Injective secondSlots := by decide
theorem thirdSlots_injective : Function.Injective thirdSlots := by decide
theorem fourthSlots_injective : Function.Injective fourthSlots := by decide

def program := sequence (AugmentRead.program firstSlots)
  (sequence (AugmentRead.program secondSlots)
    (sequence (AugmentRead.program thirdSlots) (AugmentRead.program fourthSlots)))

/-- Decode all four actual unary request fields, including the far label.
The literal self-delimiting request format is the source frontend format. -/
theorem program_runs (q : Request Nat) (S : Nat) (r : RegisterFile 4) (small : WordBound S r)
    (input : r 0=TreeWordLocalInput.requestWord q) :
    program.Runs (25*(S+1)) r (fun final => final 0=[] ∧ final 1=List.replicate q.close₁ true ∧
      final 2=List.replicate q.close₂ true ∧ final 3=List.replicate q.far true ∧
      final 4=List.replicate q.weight true ∧ WordBound S final) := by
  let a := List.replicate q.close₁ true
  let b := List.replicate q.close₂ true
  let c := List.replicate q.far true
  let w := List.replicate q.weight true
  have hprefix : r (firstSlots 0)=encodeWord a++encodeWords [b,c,w] := by
    simpa [firstSlots,TreeWordLocalInput.requestWord,TreeWordRelabel.unary,a,b,c,w] using input
  obtain ⟨first,hfirst,hp⟩ := AugmentRead.read_runs firstSlots firstSlots_injective a (encodeWords [b,c,w]) r S small hprefix
  have prefix2 : first.registers (secondSlots 0)=encodeWord b++encodeWords [c,w] := by simpa [firstSlots,secondSlots] using hp.1
  obtain ⟨second,hsecond,hq⟩ := AugmentRead.read_runs secondSlots secondSlots_injective b (encodeWords [c,w]) first.registers S hp.2.2.2 prefix2
  have prefix3 : second.registers (thirdSlots 0)=encodeWord c++encodeWords [w] := by simpa [secondSlots,thirdSlots] using hq.1
  obtain ⟨third,hthird,hr⟩ := AugmentRead.read_runs thirdSlots thirdSlots_injective c (encodeWords [w]) second.registers S hq.2.2.2 prefix3
  have prefix4 : third.registers (fourthSlots 0)=encodeWord w++[] := by simpa [thirdSlots,fourthSlots] using hr.1
  obtain ⟨fourth,hfourth,hs⟩ := AugmentRead.read_runs fourthSlots fourthSlots_injective w [] third.registers S hr.2.2.2 prefix4
  have hlast := sequence_eval (AugmentRead.program thirdSlots) (AugmentRead.program fourthSlots) _ _ _ _ _ hthird hfourth
  have hmiddle := sequence_eval (AugmentRead.program secondSlots) _ _ _ _ _ _ hsecond hlast
  have hall := sequence_eval (AugmentRead.program firstSlots) _ _ _ _ _ _ hfirst hmiddle
  have run : program.Runs (5*(S+1)+(5*(S+1)+(5*(S+1)+5*(S+1)+1)+1)+1) r
      (fun final => final 0=[] ∧ final 1=a ∧ final 2=b ∧ final 3=c ∧ final 4=w ∧ WordBound S final) := by
    refine ⟨fourth.mapState (fun q => SequenceState.second (SequenceState.second (SequenceState.second q))),?_,hs.1,?_,?_,?_,?_,hs.2.2.2⟩
    · simpa only [program,WordProgram.sequence,WordConfig.mapState] using hall
    · exact (hs.2.2.1 1 (by decide) (by decide)).trans ((hr.2.2.1 1 (by decide) (by decide)).trans
        ((hq.2.2.1 1 (by decide) (by decide)).trans (by simpa [firstSlots,a] using hp.2.1)))
    · exact (hs.2.2.1 2 (by decide) (by decide)).trans ((hr.2.2.1 2 (by decide) (by decide)).trans
        (by simpa [secondSlots,b] using hq.2.1))
    · exact (hs.2.2.1 3 (by decide) (by decide)).trans (by simpa [thirdSlots,c] using hr.2.1)
    · simpa [fourthSlots,w,WordConfig.mapState] using hs.2.1
  exact run.mono (by omega)

theorem program_runs_saved {K : Nat} (slot : Fin 5 → Fin (K+1)) (hi : Function.Injective slot)
    (q : Request Nat) (S : Nat) (r : RegisterFile K) (small : ∀ i : Fin 5,(r (slot i)).length≤S)
    (input : r (slot 0)=TreeWordLocalInput.requestWord q) :
    (program.mapRegisters slot).Runs (25*(S+1)) r (fun final => final (slot 0)=[] ∧
      final (slot 1)=List.replicate q.close₁ true ∧ final (slot 2)=List.replicate q.close₂ true ∧
      final (slot 3)=List.replicate q.far true ∧ final (slot 4)=List.replicate q.weight true ∧
      (∀ i : Fin 5,(final (slot i)).length≤S) ∧ ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let localFile : RegisterFile 4 := fun i => r (slot i)
  obtain ⟨final,he,hpost⟩ := program_runs q S localFile small input
  have hp := eval_mapRegisters program slot hi r (25*(S+1)) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hp
  have embedded : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,embedded] using hp
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2.2.2.2 i
  · intro j hj
    exact Function.extend_apply' final.registers r j hj

theorem program_finite : Finite (Control program) := by infer_instance

end QuartetApprox.MinCut.Word.CapacityDecode
