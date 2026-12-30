module

public import RTDMosaic.Tiles

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

theorem run_window (K : ℕ) (hK : 1 ≤ K) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    window (train K (x.flatMap (runPair K) ++ [K])) (K-1+i*(4*K+1)) (K+2) =
      testRefs K x[i] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      cases b <;>
        simp [runPair,testRefs,take_blockU K hK,take_blockV K hK]
    | succ i =>
      have skip (a c : ℕ) (hac : a+c=2*K+1) (as : List ℕ) :
          window (train K (a :: c :: as)) (K-1+i.succ*(4*K+1)) (K+2) =
            window (train K as) (K-1+i*(4*K+1)) (K+2) := by
        rw [Nat.succ_mul,skip_run K a _ _ _ (by omega),skip_run K c _ _ _ (by omega)]
        congr 1
        omega
      have hi' : i < bs.length := by simpa using hi
      cases b <;> simp [runPair,skip K (K+1) (by omega),skip (K+1) K (by omega),ih i hi']

/-- `thm:injection` A literal window in each tile equals the corresponding template. -/
theorem code_windows (K : ℕ) (hK : 1 ≤ K) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    localWindow K (code K x) i = testRefs K x[i] := by
  rw [localWindow,code,skip_run K K _ _ _ (by omega),
    show 3*K-1+i*(4*K+1)-(K+K) = K-1+i*(4*K+1) by omega,run_window K hK x i hi]

/-- `thm:injection` The C mean decodes every slot. -/
theorem read_code (K : ℕ) (hK : 1 ≤ K) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    readout K (code K x) i = x[i] := by
  have hz : (K:ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  obtain ⟨hu,hv⟩ := local_contrast K hK
  rw [readout,code_windows K hK x i hi]
  cases x[i] <;> simp [-Base.C,testRefs,hu,hv,hz]

/-- `thm:injection` Distinct histories yield distinct strings. -/
theorem code_injective (K : ℕ) (hK : 1 ≤ K) :
    Function.Injective (code K) := by
  intro x y hxy
  have hl := congrArg List.length hxy
  rw [code_length K hK x,code_length K hK y] at hl
  have he : x.length = y.length := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4*K+1)
    (Nat.add_left_cancel hl)
  apply List.ext_getElem he
  intro i hi hi'
  rw [←read_code K hK x i hi,hxy,read_code K hK y i hi']

theorem encode_windows (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (z : ℕ → Bool) (i : ℕ) (hi : i ≤ n) :
    localWindow K (encode K n z) i = testRefs K (z i) := by
  rw [encode,code_windows K hK _ _ (by simp;omega), List.getElem_ofFn]

theorem slot_formula (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (n : ℕ) (z : ℕ → Bool) (i : ℕ) (hi : i ≤ n) (a : Bool) :
    sampleLoss K panel (encode K n z) i a =
      if z i ≠ a then discrepancy panel (blockU K) (blockV K) else 0 := by
  rw [sampleLoss,localLoss,encode_windows K hK n z i hi]
  have he := discrepancy_symm panel (blockV K) (blockU K)
  cases z i <;> cases a <;> simp [testRefs,discrepancy_self,he]

/-- `thm:detector` The data loss equals template discrepancy times Hamming distance. -/
theorem code_data (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (n : ℕ) (z y : ℕ → Bool) :
    dataCost (sampleLoss K panel (encode K n z)) n y =
      discrepancy panel (blockU K) (blockV K) * (mismatches n z y).card := by
  rw [dataCost]
  have he := sum_congr (s₁ := range (n+1)) rfl
    (fun i hi => slot_formula K hK panel n z i (Nat.le_of_lt_succ (mem_range.mp hi)) (y i))
  rw [he,←sum_filter,sum_const,nsmul_eq_mul,mul_comm,mismatches]

/-- `thm:detector` Every optimum under the penalty threshold recovers the complete history. -/
theorem encode_recovery (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (τ : ℝ) (hτ : 0 ≤ τ) (hgap : 2*τ < discrepancy panel (blockU K) (blockV K))
    (n : ℕ) (z y : ℕ → Bool)
    (hfit : objective (sampleLoss K panel (encode K n z)) τ n y =
      best (bellman (sampleLoss K panel (encode K n z)) τ n)) :
    ∀ i ≤ n, y i = z i := by
  have ha := local_advantage panel (localWindow K (encode K n z)) (testRefs K) n z
    (discrepancy panel (blockU K) (blockV K))
    (fun i hi => by rw [encode_windows K hK n z i hi,discrepancy_self])
    (fun i hi a h => by
      change _ ≤ sampleLoss K panel (encode K n z) i a
      rw [slot_formula K hK panel n z i hi a,ite_eq_left h])
  exact dense_exact _ τ hτ n z _ 0 0 ha y (by rw [add_zero];exact hfit.le) hgap (by linarith)

end RTDMosaic
