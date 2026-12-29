module

public import CalibratedDates.Observed

@[expose] public section

open Filter Finset
open scoped BigOperators Classical Topology
noncomputable section

namespace CalibratedDates

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
variable {P : Measure (PairIndex → ℝ)} [IsProbabilityMeasure P]
variable {Q : Measure Ω} [IsProbabilityMeasure Q]
variable {w : I → ℝ} {Y : I → Ω → PairIndex → ℝ} {ρ d : ℝ}
variable {x y : Network} {K U : Set Network}

theorem unknown_loss {r t : ℝ} (f : ℝ → ℝ) :
    meet 1 r (f ∘ clip r) = meet 1 t (f ∘ clip t) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simp only [Function.comp_apply,one_mul,clip,add_sub_cancel_left]

theorem single_hybrid_sample (p : Gall) (τ : ℝ) {j : Pair} (hj : j ≠ .both) :
    pairLaw {p with join := τ} j = pairLaw p j := by
  cases j <;> first | rfl | contradiction

theorem minimum_collapse (h : Reports Q w Y P ρ d) (hp : Marginals x P) :
    let p := mean ρ (dates d) (expectation P) feature (none,false)
    0 < p ∧
    Q.real {z | ∀ i, 0 < Y i z (0,false)} ≤ risk Index w (p/2) := by
  let v := mean ρ (dates d) (expectation P) feature (none,false)
  have hv : 0 < v := (calibrator h.step h.rate (0,false) P hp.positive).1
  refine ⟨hv,(measureReal_mono ?_).trans
    (uniform_error (report_sample h) (v/2) (by positivity))⟩
  intro z hz ha
  have he : estimate w Y (dates d) feature z (none,false) = 0 := by
    apply sum_eq_zero
    intro i _
    change w i * zeroTest (0,false) (Y i z) = 0
    rw [zeroTest,ite_eq_right (not_le.mpr (hz i)),mul_zero]
  have hh := ha (none,false)
  rw [he,zero_sub,abs_neg,abs_of_pos hv] at hh
  change v ≤ v/2 at hh
  linarith

end CalibratedDates
