module
public import QuartetApprox.MinCutWordReach
@[expose] public section
namespace QuartetApprox.MinCut.Word.Reach
open WordProgram

/-- The concrete residual-search controller can be embedded in a larger
register file while preserving every caller word outside its actual writes. -/
theorem runs_saved {K n : Nat} (slot : Fin 24 → Fin (K+1)) (hi : Function.Injective slot)
    (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s : Fin n) (state : Flow.SearchState (Fin n))
    (r : RegisterFile K) (S : Nat) (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r (slot 0)=capacityArray c) (hflow : r (slot 1)=flowArray W f)
    (hW : r (slot 5)=List.replicate W true) (hn : r (slot 17)=List.replicate n true)
    (good : Flow.GoodSearch c f s state) (paths : r (slot 2)=stateArray state)
    (flag : r (slot 14)=[]) :
    (program.mapRegisters slot).Runs (800*(S+1)^4) r (fun out =>
      StreamFrame ((streamMutable writes loopSlots 23).image slot) out r ∧ WordBound S out ∧
      Flow.GoodSearch c f s (Flow.residualSearch (List.finRange n) c f n state) ∧
      out (slot 2)=stateArray (Flow.residualSearch (List.finRange n) c f n state) ∧ out (slot 14)=[]) := by
  let localFile : RegisterFile 23 := fun i => r (slot i)
  obtain ⟨final,he,post⟩ := runs_search c f W capacityBound skew bound s state localFile S
    (fun i => size _) big hcap hflow hW hn ⟨good,paths,flag⟩
  have hm := eval_mapRegisters program slot hi r (800*(S+1)^4) ⟨program.start,localFile⟩
  rw [he,Option.map_some] at hm
  have hin : Function.extend slot localFile r=r := extend_registerFile_self slot hi r
  refine ⟨final.mapRegisters slot r,?_,?_,?_,post.2.2.1.1,?_,?_⟩
  · simpa only [WordConfig.mapRegisters,WordProgram.mapRegisters,hin] using hm
  · intro j outside
    by_cases hj : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := hj
      have hout : i∉streamMutable writes loopSlots 23 := by
        intro hit
        exact outside (Finset.mem_image.mpr ⟨i,hit,rfl⟩)
      simpa only [WordConfig.mapRegisters,hi.extend_apply,localFile] using post.1 i hout
    · exact Function.extend_apply' _ _ _ hj
  · intro j
    by_cases hj : ∃ i,slot i=j
    · obtain ⟨i,rfl⟩ := hj
      simpa only [WordConfig.mapRegisters,hi.extend_apply] using post.2.1 i
    · simpa only [WordConfig.mapRegisters,Function.extend_apply' _ _ _ hj] using size j
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using post.2.2.1.2.1
  · simpa only [WordConfig.mapRegisters,hi.extend_apply] using post.2.2.1.2.2

end QuartetApprox.MinCut.Word.Reach
