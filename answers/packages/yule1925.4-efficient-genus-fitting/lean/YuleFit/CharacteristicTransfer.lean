module
public import YuleFit.SamplingLaw
@[expose] public noncomputable section
namespace YuleFit
open scoped BigOperators Topology
open MeasureTheory Filter

lemma phase_difference_lipschitz (x y : ℝ) :
    ‖Complex.exp (Complex.I*(x : ℂ))-Complex.exp (Complex.I*(y : ℂ))‖≤|x-y| := by
  have factor : Complex.exp (Complex.I*(x : ℂ))=
      Complex.exp (Complex.I*(y : ℂ))*Complex.exp (Complex.I*((x-y : ℝ):ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have difference : Complex.exp (Complex.I*(x : ℂ))-Complex.exp (Complex.I*(y : ℂ))=
      Complex.exp (Complex.I*(y : ℂ))*(Complex.exp (Complex.I*((x-y : ℝ):ℂ))-1) := by
    rw [factor]
    ring
  rw [difference,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)).trans_eq (Real.norm_eq_abs _)

lemma sample_char_error_bound (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ) {n : ℕ}
    (X Y : (Fin n → ℕ) → ℝ) (δ : ℝ) (hδ : 0<δ) :
    ‖(∫ w,Complex.exp (Complex.I*(X w : ℂ)) ∂sampleLaw t ρ ht hρ n)-
      (∫ w,Complex.exp (Complex.I*(Y w : ℂ)) ∂sampleLaw t ρ ht hρ n)‖≤
      δ+2*(sampleLaw t ρ ht hρ n).real {w | δ < |X w-Y w|} := by
  classical
  let bad : Set (Fin n → ℕ) := {w | δ < |X w-Y w|}
  have hs := (Set.to_countable bad).measurableSet
  have hX := sample_char_integrable t ρ ht hρ X
  have hY := sample_char_integrable t ρ ht hρ Y
  have hind : Integrable (bad.indicator (fun _ => (2:ℝ))) (sampleLaw t ρ ht hρ n) :=
    (integrable_const 2).indicator hs
  rw [← integral_sub hX hY]
  calc
    _ ≤ ∫ w,‖Complex.exp (Complex.I*(X w : ℂ))-Complex.exp (Complex.I*(Y w : ℂ))‖
        ∂sampleLaw t ρ ht hρ n := norm_integral_le_integral_norm _
    _ ≤ ∫ w,δ+bad.indicator (fun _ => (2:ℝ)) w ∂sampleLaw t ρ ht hρ n := by
      apply integral_mono (hX.sub hY).norm ((integrable_const δ).add hind)
      intro w
      change ‖Complex.exp (Complex.I*(X w : ℂ))-Complex.exp (Complex.I*(Y w : ℂ))‖≤
        δ+bad.indicator (fun _ => (2:ℝ)) w
      by_cases hw : w ∈ bad
      · rw [Set.indicator_of_mem hw]
        have bound := norm_sub_le (Complex.exp (Complex.I*(X w : ℂ))) (Complex.exp (Complex.I*(Y w : ℂ)))
        rw [Complex.norm_exp_I_mul_ofReal,Complex.norm_exp_I_mul_ofReal] at bound
        linarith
      · rw [Set.indicator_of_notMem hw,add_zero]
        exact (phase_difference_lipschitz (X w) (Y w)).trans (le_of_not_gt hw)
    _ = δ+2*(sampleLaw t ρ ht hρ n).real bad := by
      rw [integral_add (integrable_const δ) hind,integral_const,integral_indicator_const 2 hs]
      simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,mul_comm,mul_one]

/-- Bounded characteristic functions preserve an error that tends to zero in probability. -/
lemma sample_characteristic_transfer (t ρ : ℝ) (ht : 0<t) (hρ : 0<ρ)
    (X Y : (n : ℕ) → (Fin n → ℕ) → ℝ) (L : ℂ)
    (herror : ∀ δ : ℝ,0<δ → Tendsto (fun n : ℕ =>
      (sampleLaw t ρ ht hρ n).real {w | δ < |X n w-Y n w|}) atTop (nhds 0))
    (hY : Tendsto (fun n : ℕ => ∫ w,Complex.exp (Complex.I*(Y n w : ℂ))
      ∂sampleLaw t ρ ht hρ n) atTop (nhds L)) :
    Tendsto (fun n : ℕ => ∫ w,Complex.exp (Complex.I*(X n w : ℂ))
      ∂sampleLaw t ρ ht hρ n) atTop (nhds L) := by
  let A := fun n : ℕ => ∫ w,Complex.exp (Complex.I*(X n w : ℂ)) ∂sampleLaw t ρ ht hρ n
  let B := fun n : ℕ => ∫ w,Complex.exp (Complex.I*(Y n w : ℂ)) ∂sampleLaw t ρ ht hρ n
  have normlimit : Tendsto (fun n => ‖A n-B n‖) atTop (nhds 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le (norm_nonneg _)
    · intro b hb
      have hd : 0<b/2 := half_pos hb
      have boundlimit : Tendsto (fun n : ℕ => b/2+2*(sampleLaw t ρ ht hρ n).real
          {w | b/2 < |X n w-Y n w|}) atTop (nhds (b/2)) := by
        simpa only [mul_zero,add_zero] using
          (tendsto_const_nhds.add ((herror (b/2) hd).const_mul 2))
      filter_upwards [boundlimit.eventually (Iio_mem_nhds (half_lt_self hb))] with n hn
      exact (sample_char_error_bound t ρ ht hρ (X n) (Y n) (b/2) hd).trans_lt hn
  have difference : Tendsto (fun n => A n-B n) atTop (nhds 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_zero_right] using normlimit
  have sum := difference.add hY
  simpa only [A,B,sub_add_cancel,zero_add] using sum

end YuleFit
