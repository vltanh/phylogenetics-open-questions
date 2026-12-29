module
public import QuartetApprox.TreeWordLocalWireProgram
@[expose] public section
namespace QuartetApprox.TreeWordLocalWire
open WordProgram
set_option maxRecDepth 6000
set_option synthInstance.maxSize 20000

theorem wire_runs_saved {K : Nat} (slot : Fin 32 → Fin (K+1)) (hi : Function.Injective slot)
    (B : Tree Nat) (extra : Finset Nat) (loc : Nat → Finset Nat) (e : Finset Nat) (he : e∈edgeNames B)
    (n S : Nat) (sub : extra⊆Finset.range n) (nS : n ≤ S) (data : Profile) (r : RegisterFile K)
    (input : r (slot 18)=inputCode 3 n data)
    (array : r (slot 15)=encodeWords (TreeWordClassAt.words (TreeWordRouteData.classes B extra loc e n)))
    (small : StreamSmall S (18 : Fin 32) 20 (fun i => r (slot i))) (oldAcc : (r (slot 20)).length ≤ S)
    (wireSize : (TreeWordLocalInput.inputWord B extra loc (completeRequests n data) e).length ≤ S) :
    (program.mapRegisters slot).Runs (clock S) r (fun final =>
      final (slot 0)=TreeWordLocalInput.inputWord B extra loc (completeRequests n data) e ∧
      (∀ i,(final (slot i)).length ≤ S) ∧ final (slot 15)=r (slot 15) ∧
      ∀ j,(¬∃ i,slot i=j) → final j=r j) := by
  let smallFile : RegisterFile 31 := fun i => r (slot i)
  obtain ⟨final,heval,hpost⟩ := wire_runs B extra loc e he n S sub nS data smallFile input array small oldAcc wireSize
  have hembed : Function.extend slot smallFile r=r := extend_registerFile_self slot hi r
  have hh := eval_mapRegisters program slot hi r (clock S) ⟨program.start,smallFile⟩
  rw [heval,Option.map_some] at hh
  refine ⟨final.mapRegisters slot r,?_,?_,?_,?_,?_⟩
  · simpa only [WordProgram.mapRegisters,WordConfig.mapRegisters,hembed] using hh
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.1
  · intro i
    simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.1 i
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using hpost.2.2
  · intro j hj
    exact Function.extend_apply' _ _ _ hj

end QuartetApprox.TreeWordLocalWire
