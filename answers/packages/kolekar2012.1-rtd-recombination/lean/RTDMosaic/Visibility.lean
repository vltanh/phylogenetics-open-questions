module

public import RTDMosaic.Blocks
public import RTDMosaic.Confidence

@[expose] public section

noncomputable section
open Finset

namespace RTDMosaic

theorem discrepancy_self (panel : Finset DNA) (s : DNA) :
    discrepancy panel s s = 0 := by
  simp [discrepancy,component]

theorem discrepancy_symm (panel : Finset DNA) (s t : DNA) :
    discrepancy panel s t = discrepancy panel t s := by
  refine sum_congr rfl (fun w hw => ?_)
  unfold component
  ring

theorem best_bool (f : Bool → ℝ) : best f = min (f false) (f true) := by
  apply le_antisymm
  · exact le_min (best_le f false) (best_le f true)
  · obtain ⟨a,ha⟩ := best_attains f
    rw [ha]
    cases a
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem gain_two (c : ℕ → Bool → ℝ) (τ : ℝ) :
    gain c τ 1 =
      min (c 0 false + c 1 false) (c 0 true + c 1 true) -
        min (c 1 false + min (c 0 false) (τ + min (c 0 false) (c 0 true)))
          (c 1 true + min (c 0 true) (τ + min (c 0 false) (c 0 true))) := by
  simp only [gain,best_bool,dataCost,sum_range_succ,range_zero,sum_empty,zero_add,bellman]

/-- `thm:local` The local gain separates the parents and the single splice. -/
theorem test_gain_exact (K : ℕ) (hK : 1 ≤ K) (panel : Finset DNA)
    (hc : [Base.C] ∈ panel) (τ : ℝ) (hτ : 0 ≤ τ) (hsmall : τ < (K:ℝ)^2) :
    testGain K panel τ (familyP K) = 0 ∧ testGain K panel τ (familyQ K) = 0 ∧
    testGain K panel τ (familyR K) = discrepancy panel (blockU K) (blockV K) - τ ∧
    0 < testGain K panel τ (familyR K) := by
  have hd := hsmall.trans_le (panel_gap K hK panel hc)
  obtain ⟨p₀,p₁,q₀,q₁,r₀,r₁⟩ := family_windows K hK
  have hs := discrepancy_symm panel (blockV K) (blockU K)
  simp only [testGain,gain_two,localLoss,testRefs,p₀,p₁,q₀,q₁,r₀,r₁,Bool.false_eq_true,
    ite_false,ite_true,discrepancy_self,hs,zero_add,add_zero]
  generalize discrepancy panel (blockU K) (blockV K) = d at *
  simp [min_eq_left (show 0 ≤ d by linarith), min_eq_right (show 0 ≤ d by linarith),
    min_eq_left hτ,min_eq_right hd.le,
    min_eq_left (show 0 ≤ d + τ by linarith), min_eq_right (show 0 ≤ d + τ by linarith),
    min_eq_left (show 0 ≤ d + d by linarith), min_eq_right (show 0 ≤ d + d by linarith),
    sub_pos.mpr hd]

end RTDMosaic
