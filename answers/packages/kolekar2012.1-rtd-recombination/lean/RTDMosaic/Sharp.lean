module

public import RTDMosaic.Centre

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

theorem step_switch (n p : ℕ) (hp : 1 ≤ p) (hn : p ≤ n) :
    switches n (stepAt p) = {p} := by
  ext i
  simp only [mem_switches,mem_singleton,stepAt,ne_eq,decide_eq_decide]
  omega

theorem step_runs (n p r : ℕ) (hp : 1 ≤ p) (hn : p ≤ n) (hl : r ≤ p) (hr : p+r ≤ n+1) :
    Runs n r r (stepAt p) := by
  simp only [Runs,step_switch n p hp hn,mem_singleton]
  refine ⟨by omega,?_,?_⟩
  · intro b hb
    exact hb.symm ▸ ⟨hl,hr⟩
  · intro b hb d hd hbd
    omega

theorem step_errors (n p q : ℕ) (hp : p ≤ n+1) (hq : q ≤ n+1) :
    (mismatches n (stepAt p) (stepAt q)).card = (p-q)+(q-p) := by
  have he : mismatches n (stepAt p) (stepAt q) = Ico (min p q) (max p q) := by
    ext i
    simp only [mismatches,mem_filter,mem_range,mem_Ico,stepAt,ne_eq,decide_eq_decide]
    omega
  rw [he,Nat.card_Ico]
  omega

/-- `thm:injection` Indexed histories are recovered at all observed positions. -/
theorem read_encode (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (x : ℕ → Bool) :
    ∀ i ≤ n, readout K (encode K n x) i = x i := by
  intro i hi
  rw [encode,read_code K hK _ _ (by simp;omega),List.getElem_ofFn]

theorem errors_encode (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (x z : ℕ → Bool) :
    mismatches n (readout K (encode K n x)) z = mismatches n x z := by
  ext i
  simp only [mismatches,mem_filter,mem_range]
  by_cases hi : i ≤ n
  · rw [read_encode K hK n x i hi]
  · simp [show ¬i<n+1 by omega]

/-- `prop:threshold` At run length twice the budget a constant and a changing history can give the same observation. -/
theorem count_threshold (K e : ℕ) (hK : 1 ≤ K) (he : 0 < e) :
    let n := 4*e-1
    let s := encode K n (stepAt (3*e))
    let z := stepAt (4*e)
    let y := stepAt (2*e)
    Runs n (2*e) (2*e) z ∧ Runs n (2*e) (2*e) y ∧
      switches n z = ∅ ∧ switches n y = {2*e} ∧
      (mismatches n (readout K s) z).card = e ∧ (mismatches n (readout K s) y).card = e := by
  dsimp only
  have hs : switches (4*e-1) (stepAt (4*e)) = ∅ := by
    ext i
    simp only [mem_switches,notMem_empty,iff_false,stepAt,ne_eq,decide_eq_decide]
    omega
  rw [errors_encode K hK,errors_encode K hK,step_errors _ _ _ (by omega) (by omega),
    step_errors _ _ _ (by omega) (by omega)]
  exact ⟨by simp [Runs,hs]; omega,step_runs _ _ _ (by omega) (by omega) le_rfl (by omega),
    hs,step_switch _ _ (by omega) (by omega),by omega,by omega⟩

/-- `thm:sharp` Every location estimator on raw strings incurs the stated worst case error. -/
theorem radius_lower (K e q : ℕ) (hK : 1 ≤ K) (he : 0 < e) (hq : 2*e+1 ≤ q)
    (guess : DNA → ℕ) :
    let n := 2*q+2*e-1
    let s := encode K n (stepAt (q+e))
    ∃ z, possible n e (readout K s) z ∧ Runs n q q z ∧
      ∃ b, switches n z = {b} ∧ (guess s + e ≤ b ∨ b + e ≤ guess s) := by
  dsimp only
  let n := 2*q+2*e-1
  let s := encode K n (stepAt (q+e))
  by_cases h : q+e ≤ guess s
  · refine ⟨stepAt q,⟨?_,step_runs _ _ _ (by omega) (by omega) hq (by omega)⟩,
      step_runs _ _ _ (by omega) (by omega) le_rfl (by omega),
      q,step_switch _ _ (by omega) (by omega),Or.inr h⟩
    rw [errors_encode K hK,step_errors _ _ _ (by omega) (by omega)]
    omega
  · refine ⟨stepAt (q+2*e),⟨?_,step_runs _ _ _ (by omega) (by omega) (by omega) (by omega)⟩,
      step_runs _ _ _ (by omega) (by omega) (by omega) (by omega),
      q+2*e,step_switch _ _ (by omega) (by omega),Or.inl ?_⟩
    · rw [errors_encode K hK,step_errors _ _ _ (by omega) (by omega)]
      omega
    · change guess s + e ≤ q+2*e
      omega

end RTDMosaic
