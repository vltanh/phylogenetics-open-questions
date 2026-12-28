import RootOptimization.Sampling

set_option autoImplicit false

namespace RootOptimization

theorem epochs_give_msc (u v : ℝ) (g : Fin 3) : fromEpochs u v g = mscLaw (u * v) g := by
  fin_cases g <;>
    simp [fromEpochs, mscLaw, ancestralSplit, Fin.sum_univ_succ,
      Fintype.sum_bool] <;> ring

theorem msc_probability (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    IsProbability (mscLaw z) := by
  constructor
  · intro g
    fin_cases g <;> simp [mscLaw] <;> linarith
  · simp [mscLaw, Fin.sum_univ_succ]
    ring

theorem msc_root_gap (z : ℝ) :
    expected (mscLaw z) 0 1 - expected (mscLaw z) 0 0 = 4 * z / 3 := by
  have hn : ∑ g : Fin 3, mscLaw z g = 1 := by
    simp [mscLaw, Fin.sum_univ_succ]
    ring
  rw [expected_root_gap _ hn]
  simp [mscLaw]
  ring

theorem msc_balanced_loses (z : ℝ) (hz : 0 < z) :
    expected (mscLaw z) 0 0 < expected (mscLaw z) 0 1 := by
  have h := msc_root_gap z
  linarith

theorem msc_success_mass (z : ℝ) (m : ℕ) :
    eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0) = (1 - 2 * z / 3) ^ m := by
  simpa [mscLaw] using balanced_success_mass (mscLaw z) 0 m

theorem msc_success_tends_zero (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    Filter.Tendsto (fun m : ℕ => eventMass (mscLaw z) (fun xs : Fin m → Fin 3 =>
      SampleMaximizer (List.ofFn xs) 0 0)) Filter.atTop (nhds 0) := by
  apply balanced_success_tends_zero (mscLaw z) (msc_probability z hz.le hz1) 0
  simp [mscLaw]
  linarith

theorem finite_lengths_give_positive_survival (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < Real.exp (-(x + y)) ∧ Real.exp (-(x + y)) ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    linarith

end RootOptimization
