module

public import LinkedConcordance.Duration
public import LinkedConcordance.Clock

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


/-- `prop:fixed` The generating function of the event count is exponential. -/
theorem poisson_factor (x y : ℝ) :
    HasSum (fun j => poissonTerm x j * y ^ j) (Real.exp (x * (y - 1))) := by
  have h := (realHasSum (x * y)).mul_left (Real.exp (-x))
  rw [← Real.exp_add, show -x + x * y = x * (y - 1) by ring] at h
  exact h.congr_fun fun j => by unfold poissonTerm; rw [mul_pow]; ring

/-- `prop:hazard` A constant hazard on a closed set gives exponential survival. -/
theorem constant_hazard {V : Type*} [Fintype V] [DecidableEq V] (p : Matrix V V ℝ)
    (D : Set V) (closed : ∀ u ∈ D, ∀ v, p u v ≠ 0 → v ∈ D)
    (v : V → ℝ) (L t c : ℝ) (hL : 0 < L)
    (h : ∀ u ∈ D, p.mulVec v u = (1 - c / L) * v u) (i : V) (hi : i ∈ D) :
    HasSum (fun j => poissonTerm (L * t) j * (p ^ j).mulVec v i)
      (Real.exp (-c * t) * v i) := by
  have pow (j : ℕ) (u : V) (hu : u ∈ D) :
      (p ^ j).mulVec v u = (1 - c / L) ^ j * v u := by
    induction j generalizing u with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' p, ← Matrix.mulVec_mulVec, pow_succ, mul_assoc, ← h u hu]
      change ∑ z, p u z * (p ^ j).mulVec v z = _ * ∑ z, p u z * v z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases he : p u z = 0
      · rw [he]; ring
      rw [ih z (closed _ hu z he)]
      ring
  have e := (poisson_factor (L * t) (1 - c / L)).mul_right (v i)
  rw [show L * t * (1 - c / L - 1) = -c * t by field_simp; ring] at e
  exact e.congr_fun fun j => by rw [pow j i hi, mul_assoc]

/-- `thm:duration` Integrating the entire tilted propagator reduces to a finite linear solve. -/
theorem integrated_action {V : Type*} [Fintype V] [DecidableEq V] (p : Matrix V V ℝ)
    (hp : substochastic p) (v : V → ℝ) (i : V)
    (L rate r : ℝ) (hL : 0 < L) (hrate : 0 < rate) (hr : 0 ≤ r) :
    (∫ t in Set.Ioi (0 : ℝ), rate * Real.exp (-rate * t) * Real.exp (-r * t) *
      (Matrix.of (epochEntry (p - 1) (L * t))).mulVec v i) =
      rate / (rate + r) * solve ((L / (L + rate + r)) • p)
        (fun u => (1 - L / (L + rate + r)) * v u) i := by
  let q := L / (L + rate + r)
  let z := rate / (L + rate + r)
  have hq : 0 ≤ q := by unfold q; positivity
  have hl : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let d := Duration.geometric q hq hl
  let g := fun (j : ℕ) (t : ℝ) =>
    rate * Real.exp (-rate * t) * Real.exp (-r * t) * poissonTerm (L * t) j
  let f := fun (j : ℕ) (t : ℝ) => g j t * (p ^ j).mulVec v i
  let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
  have hj (j : ℕ) : ∫ t, g j t ∂μ = z * q ^ j := epoch_integral L rate r hL hrate hr j
  have hg (j : ℕ) : Integrable (g j) μ := by
    by_contra hf
    have hpos : 0 < z * q ^ j := by unfold z q; positivity
    exact hpos.ne' ((hj j).symm.trans (integral_undef hf))
  have hfn (j : ℕ) :
      ∫ t, ‖f j t‖ ∂μ = z * q ^ j * |(p ^ j).mulVec v i| := by
    rw [← hj, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [show ∀ᵐ t ∂μ, t ∈ Set.Ioi (0 : ℝ) from
      ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hnn : 0 ≤ g j t := by unfold g poissonTerm; positivity
    rw [Real.norm_eq_abs]
    dsimp [f]
    rw [abs_mul, abs_of_nonneg hnn]
  have hsum : Summable fun j => ∫ t, ‖f j t‖ ∂μ := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
      (fun a => |v a|) ⟨i, Finset.mem_univ _⟩
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) ?_
      (((hasSum_geometric_of_lt_one hq hl).mul_left z).mul_right |v a|).summable
    intro j
    rw [hfn]
    exact mul_le_mul_of_nonneg_left (substochastic_vec (substochastic_pow hp j) v
      (fun k => ha k (Finset.mem_univ _)) i) (by dsimp [z]; positivity)
  have hint := hasSum_integral_of_summable_integral_norm
    (F := f) (fun j => (hg j).mul_const _) hsum
  have he : (∫ t in Set.Ioi (0 : ℝ), rate * Real.exp (-rate * t) * Real.exp (-r * t) *
      (Matrix.of (epochEntry (p - 1) (L * t))).mulVec v i) =
      ∫ t, ∑' j, f j t ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioi (0 : ℝ))
      measurableSet_Ioi] with t ht
    have hab := (duration_action (.fixed (L * t) (mul_nonneg hL.le (le_of_lt ht))) hp v i).mul_left
      (rate * Real.exp (-rate * t) * Real.exp (-r * t))
    exact (HasSum.tsum_eq (hab.congr_fun (g := fun j => f j t)
      fun j => by dsimp [f, g, Duration.weight]; ring)).symm
  rw [he]
  refine hint.unique (((duration_action d hp v i).mul_left (rate / (rate + r))).congr_fun ?_)
  intro j
  dsimp [f, d, Duration.weight]
  rw [integral_mul_const, hj]
  have hz : z = rate / (rate + r) * (1 - q) := by
    dsimp [z, q]
    field_simp
    ring
  rw [hz]
  ring

end LinkedConcordance
