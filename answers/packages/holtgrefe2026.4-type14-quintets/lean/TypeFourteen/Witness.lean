module

public import TypeFourteen.RoleDefs

@[expose] public noncomputable section
namespace TypeFourteenProof
open TypeFourteen


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem integral_test :
    candidates.all (fun t => decide (testArea sample t = 0 ↔ t = standard)) = true := by
  decide +kernel

lemma signal_cast (p : Coords ℤ) (a b c d : Fin 6) :
    signal (fun i => (p i : ℝ)) a b c d = ((signal p a b c d : ℤ) : ℝ) := by
  simp [signal,contribution,Int.cast_sum,Int.cast_prod,apply_ite]

lemma test_cast (p : Coords ℤ) (t : Assignment) :
    testArea (fun i => (p i : ℝ)) t = ((testArea p t : ℤ) : ℝ) := by
  simp [testArea,testPoint,signal_cast]

theorem outside_witness (t : Assignment) (ht : t ∈ candidates) (h : t ≠ standard) :
    testArea (fun i => (sample i : ℝ)) t ≠ 0 := by
  rw [test_cast]
  have he : testArea sample t = 0 ↔ t = standard :=
    of_decide_eq_true (List.all_eq_true.mp integral_test t ht)
  exact_mod_cast mt he.mp h

end TypeFourteenProof
