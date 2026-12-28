module
public import QuartetApprox.MinCutWordReachData
@[expose] public section
namespace QuartetApprox.MinCut.Word.Reach
open WordProgram

set_option maxHeartbeats 3000000 in
theorem runs_body {n : Nat} (c : Flow.Capacity (Fin n)) (f : Flow.Assignment (Fin n))
    (W : Nat) (capacityBound : ∀ x y,c x y≤W) (skew : ∀ x y,f x y= -f y x)
    (bound : ∀ x y,f x y≤(c x y : Int)) (s : Fin n) (state : Flow.SearchState (Fin n))
    (r : RegisterFile 23) (S : Nat) (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hflow : r 1=flowArray W f)
    (hW : r 5=List.replicate W true) (hn : r 17=List.replicate n true)
    (code : Code c f s state r) :
    body.Runs (700*(S+1)^3) r (fun out => StreamFrame writes out r ∧ WordBound S out ∧
      Code c f s (Flow.grow (List.finRange n) c f state) out) := by
  have cast0 : slots (0 : Fin 21)=(0 : Fin 24) := by decide
  have cast1 : slots (1 : Fin 21)=(1 : Fin 24) := by decide
  have cast2 : slots (2 : Fin 21)=(2 : Fin 24) := by decide
  have cast5 : slots (5 : Fin 21)=(5 : Fin 24) := by decide
  have cast14 : slots (14 : Fin 21)=(14 : Fin 24) := by decide
  have cast17 : slots (17 : Fin 21)=(17 : Fin 24) := by decide
  have run := runs_grow c f W capacityBound skew bound s state code.1 (small r) S
    (fun i => size _) big
    (by simpa only [small,cast0] using hcap)
    (by simpa only [small,cast1] using hflow)
    (by simpa only [small,cast2] using code.2.1)
    (by simpa only [small,cast5] using hW)
    (by simpa only [small,cast17] using hn)
    (by simpa only [small,cast14] using code.2.2)
  obtain ⟨final,he,post⟩ := run
  have hm := eval_mapRegisters growProgram slots slots_injective r (700*(S+1)^3)
    ⟨growProgram.start,small r⟩
  rw [he,Option.map_some] at hm
  have hin : Function.extend slots (small r) r=r := extend_registerFile_self slots slots_injective r
  refine ⟨final.mapRegisters slots r,?_,?_,?_,?_,?_,?_⟩
  · simpa only [body,WordConfig.mapRegisters,WordProgram.mapRegisters,hin] using hm
  · intro j outside
    by_cases hj : ∃ i,slots i=j
    · obtain ⟨i,rfl⟩ := hj
      have hi : i∉growthWrites := by
        intro him
        exact outside (Finset.mem_image.mpr ⟨i,him,rfl⟩)
      simpa only [WordConfig.mapRegisters,slots_injective.extend_apply,small] using post.1 i hi
    · exact Function.extend_apply' _ _ _ hj
  · intro j
    by_cases hj : ∃ i,slots i=j
    · obtain ⟨i,rfl⟩ := hj
      simpa only [WordConfig.mapRegisters,slots_injective.extend_apply] using post.2.1 i
    · simpa only [WordConfig.mapRegisters,Function.extend_apply' _ _ _ hj] using size j
  · exact Flow.grow_good (List.finRange n) c f s state code.1
  · change Function.extend slots final.registers r 2=stateArray (Flow.grow (List.finRange n) c f state)
    rw [← cast2,slots_injective.extend_apply]
    exact post.2.2.1
  · change Function.extend slots final.registers r 14=[]
    rw [← cast14,slots_injective.extend_apply]
    exact post.2.2.2

end QuartetApprox.MinCut.Word.Reach
