module
public import QuartetApprox.MinCutWordGlobalBody
public import QuartetApprox.MinCutWordRangePrefix
@[expose] public section
namespace QuartetApprox.MinCut.Word.Global
open WordProgram

def outerSlots : Fin 3 → Fin 40 := ![17,35,36]
theorem outerSlots_injective : Function.Injective outerSlots := by decide
def loopProgram := rangeProgram bodyProgram outerSlots (24 : Fin 40)
def loopWrites := streamMutable bodyWrites outerSlots (24 : Fin 40)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem runs_loop {n : Nat} (positive : 0<n) (c : Flow.Capacity (Fin n)) (W S : Nat)
    (capacityBound : ∀ x y,c x y≤W) (sourceBound : ∑ y,c ⟨0,positive⟩ y≤W)
    (r : RegisterFile 39) (size : WordBound S r) (big : storageBound n W≤S)
    (hcap : r 0=capacityArray c) (hW : r 5=List.replicate W true)
    (hn : r 17=List.replicate n true) (progress : Progress c ⟨0,positive⟩ 0 r) :
    loopProgram.Runs (6000*(S+1)^6) r (fun out => StreamFrame loopWrites out r ∧ WordBound S out ∧
      Progress c ⟨0,positive⟩ n out) := by
  let s : Fin n := ⟨0,positive⟩
  have updateCode : ∀ k current i word,(i=(24 : Fin 40) ∨ i=outerSlots 1 ∨ i=outerSlots 2) →
      Progress c s k current → Progress c s k (Function.update current i word) := by
    intro k current i word hi hprogress
    rcases hi with rfl | rfl | rfl
    · exact Progress.update c s k current 24 word (by decide) (by decide) (by decide) hprogress
    · exact Progress.update c s k current (outerSlots 1) word (by decide) (by decide) (by decide) hprogress
    · exact Progress.update c s k current (outerSlots 2) word (by decide) (by decide) (by decide) hprogress
  have step : ∀ cursor : Nat,cursor<n → ∀ current,
      StreamFrame loopWrites current r → WordBound S current → Progress c s cursor current →
      current (outerSlots 0)=List.replicate n true → current 24=List.replicate cursor true → current (outerSlots 2)=[] →
      bodyProgram.Runs (5000*(S+1)^5) current (fun out => StreamFrame bodyWrites out current ∧ WordBound S out ∧
        Progress c s (cursor+1) out) := by
    intro cursor hc current frame sz code hn' hcursor htemp
    have fixed : ∀ j : Fin 40,j∈({0,5,17} : Finset (Fin 40)) → current j=r j := by
      intro j hj
      have outside : ∀ j : Fin 40,j∈({0,5,17} : Finset (Fin 40)) → j∉loopWrites := by decide
      exact frame j (outside j hj)
    exact runs_body positive c W S cursor capacityBound hc sourceBound current sz big
      ((fixed 0 (by decide)).trans hcap) ((fixed 5 (by decide)).trans hW)
      ((fixed 17 (by decide)).trans hn) hcursor code
  have run := rangePrefix_runs bodyProgram outerSlots outerSlots_injective (24 : Fin 40)
    (by decide) (by decide) (by decide) bodyWrites (by decide) (by decide) (by decide) (by decide)
    n S (5000*(S+1)^5) ((storageBound_basics n W).1.trans big) (Progress c s) updateCode r hn size progress step
  have one : 1≤(S+1)^5 := Nat.one_le_pow 5 (S+1) (by omega)
  have linear : S+1≤(S+1)^6 := by
    simpa only [Nat.one_mul,pow_succ] using Nat.mul_le_mul_right (S+1) one
  have budget : S*(5000*(S+1)^5+15)+16≤6000*(S+1)^6 := by
    calc
      _ ≤ (S+1)*(5000*(S+1)^5+15)+16 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ S)) 16
      _ = 5000*(S+1)^6+15*(S+1)+16 := by ring
      _ ≤ _ := by omega
  exact (run.mono budget).post (fun out hp => ⟨hp.1,hp.2.1,hp.2.2.1⟩)

end QuartetApprox.MinCut.Word.Global
