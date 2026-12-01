module
public import QuartetApprox.TreeWordRouteEmit
@[expose] public section
namespace QuartetApprox.TreeWordRouteEmit
open WordProgram
variable {K : Nat}

def framedRecord (slot : Fin 7 → Fin (K+1)) (keep : Fin 3 → Bool) (r : RegisterFile K) :=
  TreeWordRouteRecord.record keep (fun i => r (slot i))

def framedResult (slot : Fin 7 → Fin (K+1)) (keep : Fin 3 → Bool) (r : RegisterFile K) :=
  Function.update (Function.update (Function.update (Function.update r (slot 3) []) (slot 4) []) (slot 5) [])
    (slot 6) ((encodeWord (framedRecord slot keep r)).reverse++r (slot 6))

theorem eval_record_saved (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (keep : Fin 3 → Bool) (r : RegisterFile K)
    (h3 : r (slot 3)=[]) (h4 : r (slot 4)=[]) (h5 : r (slot 5)=[]) :
    ((program keep).mapRegisters slot).eval (clock keep (fun i => r (slot i)))
      ⟨(program keep).start,r⟩=some ⟨.second (.second (.second .halt)),framedResult slot keep r⟩ := by
  let small : RegisterFile 6 := fun i => r (slot i)
  have hembed : Function.extend slot small r=r := extend_registerFile_self slot hi r
  have hfinal : Function.extend slot (resultRegisters keep small) r=framedResult slot keep r := by
    unfold resultRegisters emittedRegisters
    rw [← update_extend_registers slot hi,← update_extend_registers slot hi,
      ← update_extend_registers slot hi,← update_extend_registers slot hi,hembed]
    rfl
  have h := eval_mapRegisters (program keep) slot hi r (clock keep small) ⟨(program keep).start,small⟩
  rw [eval_record keep small h3 h4 h5,Option.map_some] at h
  simpa only [WordConfig.mapRegisters,hembed,hfinal,small] using h

theorem record_runs_saved (slot : Fin 7 → Fin (K+1)) (hi : Function.Injective slot)
    (keep : Fin 3 → Bool) (r : RegisterFile K) (S : Nat)
    (h0 : (r (slot 0)).length ≤ S) (h1 : (r (slot 1)).length ≤ S) (h2 : (r (slot 2)).length ≤ S)
    (h3 : r (slot 3)=[]) (h4 : r (slot 4)=[]) (h5 : r (slot 5)=[]) :
    ((program keep).mapRegisters slot).Runs (200*(S+1)) r (fun final => final=framedResult slot keep r) := by
  have h : ((program keep).mapRegisters slot).Runs (clock keep (fun i => r (slot i))) r
      (fun final => final=framedResult slot keep r) := by
    rw [Runs]
    refine ⟨⟨.second (.second (.second .halt)),framedResult slot keep r⟩,?_,rfl⟩
    rw [show ((program keep).mapRegisters slot).start=(program keep).start from rfl]
    exact eval_record_saved slot hi keep r h3 h4 h5
  exact h.mono (clock_poly keep (fun i => r (slot i)) S h0 h1 h2)

theorem framed_frame (slot : Fin 7 → Fin (K+1)) (keep : Fin 3 → Bool) (r : RegisterFile K)
    (j : Fin (K+1)) (h3 : j≠slot 3) (h4 : j≠slot 4) (h5 : j≠slot 5) (h6 : j≠slot 6) :
    framedResult slot keep r j=r j := by
  simp only [framedResult,Function.update_of_ne h3,Function.update_of_ne h4,
    Function.update_of_ne h5,Function.update_of_ne h6]

end QuartetApprox.TreeWordRouteEmit
