module

public import MaternalHistory.Defs
import all MaternalHistory.Defs

public noncomputable section

namespace MaternalHistory

open scoped BigOperators
open intervalIntegral

/-- The conditional geometric multicopy probability is bounded by the birth/death ratio. -/
theorem subcritical_terminal_bound (birth death T : ℝ)
    (hbirth : 0 ≤ birth) (hsub : birth < death) (hT : 0 ≤ T) :
    extraCopyProb birth death T ≤ birth / death := by
  have hdeath := hbirth.trans_lt hsub
  have hne : birth ≠ death := hsub.ne
  let v := Real.exp (-(birth - death) * T)
  have hv : 1 ≤ v := Real.one_le_exp (mul_nonneg (by linarith) hT)
  have dpos : 0 < death * v - birth := by nlinarith [mul_nonneg hdeath.le (sub_nonneg.mpr hv)]
  unfold extraCopyProb
  rw [ite_eq_right hne]
  change birth * (1 - v) / (birth - death * v) ≤ birth / death
  rw [show birth * (1 - v) = -(birth * (v - 1)) by ring,
      show birth - death * v = -(death * v - birth) by ring, neg_div_neg_eq]
  rw [div_le_div_iff₀ dpos hdeath]
  nlinarith [mul_nonneg hbirth (sub_nonneg.mpr hsub.le)]

private theorem exponential_primitive {c T : ℝ} (hc : 0 < c) :
    (∫ s in (0 : ℝ)..T, Real.exp (-c * s)) = (1 - Real.exp (-c * T)) / c := by
  let f : ℝ → ℝ := fun s => -(Real.exp (-c * s) / c)
  have hd (s : ℝ) : HasDerivAt f (Real.exp (-c * s)) s := by
    have hnode : HasDerivAt (fun x : ℝ => -c * x) (-c) s := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-c)
    have hh := ((hnode.exp).div_const c).neg
    have he : -(Real.exp (-c * s) * (-c) / c) = Real.exp (-c * s) := by
      field_simp [hc.ne']
    exact he ▸ hh
  have hcont : Continuous (fun x : ℝ => Real.exp (-c * x)) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable _ _)]
  simp [f, sub_div]
  ring

/-- The pair-exposure integrals admit the terminal width bound. -/
theorem width_exposure_bound (birth c T : ℝ)
    (hc : 0 < c) (hT : 0 ≤ T) :
    pairExposure birth c T ≤ (birth + birth ^ 2 * T) * (1 - Real.exp (-c * T)) / c := by
  let e : ℝ → ℝ := fun s => Real.exp (-c * s)
  have h : (∫ s in (0 : ℝ)..T, (T - s) * e s) ≤ T * ∫ s in (0 : ℝ)..T, e s := by
    rw [← integral_const_mul]
    have h₁ : Continuous (fun s : ℝ => (T - s) * e s) := by unfold e; fun_prop
    have h₂ : Continuous (fun s : ℝ => T * e s) := by unfold e; fun_prop
    apply integral_mono_on hT (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
    exact fun s hs => mul_le_mul_of_nonneg_right (sub_le_self _ hs.1) (Real.exp_pos _).le
  have G : (∫ s in (0 : ℝ)..T, e s) = (1 - Real.exp (-c * T)) / c :=
    exponential_primitive hc
  unfold pairExposure
  change birth * (∫ s in (0 : ℝ)..T, e s) +
      birth ^ 2 * (∫ s in (0 : ℝ)..T, (T - s) * e s) ≤ _
  rw [G] at h ⊢
  calc
    _ ≤ birth * ((1 - Real.exp (-c * T)) / c) +
        birth ^ 2 * (T * ((1 - Real.exp (-c * T)) / c)) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h (sq_nonneg birth))
    _ = _ := by ring

private theorem geometric_first_moment {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun n : ℕ => (n + 1 : ℕ) * q ^ n) (1 / (1 - q) ^ 2) := by
  simpa only [Nat.choose_one_right] using
    hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 (r := q)
      (by simpa [Real.norm_of_nonneg hq0] using hq1)

/-- Size biasing the positive geometric law gives the displayed total expected copy count. -/
theorem size_biased_geometric_total {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun n : ℕ => (n + 1 : ℕ) * positiveGeom b (n + 1)) (1 - b)⁻¹ := by
  have h := (geometric_first_moment hb0 hb1).mul_left (1 - b)
  have hn : 1 - b ≠ 0 := by linarith
  convert h using 1
  · funext n
    simp [positiveGeom]
    ring
  · field_simp [hn]

/-- A size-biased geometric count exceeds one with probability 2b minus b squared. -/
theorem size_biased_geometric_multicopy {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (∑' n : ℕ, (n + 2 : ℕ) * positiveGeom b (n + 2)) / (1 - b)⁻¹ = 2 * b - b ^ 2 := by
  have hsum := size_biased_geometric_total hb0 hb1
  have ht := hsum.tsum_eq
  have hn : 1 - b ≠ 0 := by linarith
  rw [hsum.summable.tsum_eq_zero_add] at ht
  simp only [Nat.zero_add, Nat.cast_one, one_mul] at ht
  have he : (∑' n : ℕ, (n + 2 : ℕ) * positiveGeom b (n + 2)) = (1 - b)⁻¹ - (1 - b) := by
    have h0 : positiveGeom b 1 = 1 - b := by simp [positiveGeom]
    rw [h0] at ht
    linarith
  rw [he]
  field_simp [hn]; ring

/-- Differentiation of the zero-inflated geometric generating function gives the thinning factor. -/
theorem pruned_side_geometric_law (a b s : ℝ) (hq0 : 0 ≤ b * s) (hq1 : b * s < 1) :
    HasSum (fun n : ℕ => a * positiveGeom b (n + 1) * (n + 1 : ℕ) * s ^ n)
      (a * (1 - b) / (1 - b * s) ^ 2) := by
  have h := (geometric_first_moment hq0 hq1).mul_left (a * (1 - b))
  convert h using 1
  · funext n
    simp [positiveGeom, mul_pow]
    ring
  · ring

/-- The sole surviving interior lineage factor for the zero-inflated geometric law. -/
theorem pruned_side_lineage_factor (birth death T s : ℝ)
    (hq0 : 0 ≤ extraCopyProb birth death T * s)
    (hq1 : extraCopyProb birth death T * s < 1) :
    HasSum (fun n : ℕ => lineageMass birth death T (n + 1) * (n + 1 : ℕ) * s ^ n)
      (survival birth death T * (1 - extraCopyProb birth death T) /
        (1 - extraCopyProb birth death T * s) ^ 2) := by
  simpa [lineageMass] using
    pruned_side_geometric_law (survival birth death T) (extraCopyProb birth death T) s hq0 hq1

/-- The ordered terminal integral reduces to a divided power when loss and coalescence vanish. -/
theorem ordered_no_loss (birth T : ℝ) (m k j : ℕ) (U : ℝ) :
    birth ^ j * orderedMass birth 0 0 T m k j U =
      (Real.exp (-birth * (T - U)) - Real.exp (-birth * T)) ^ j / (j.factorial : ℝ) := by
  induction j generalizing U with
  | zero => simp [orderedMass]
  | succ j ih =>
    let base : ℝ → ℝ := fun u => Real.exp (-birth * (T - u)) - Real.exp (-birth * T)
    let primitive : ℝ → ℝ := fun u => base u ^ (j + 1) / ((j + 1).factorial : ℝ)
    have db (s : ℝ) :
        HasDerivAt base (birth * Real.exp (-birth * (T - s))) s := by
      have hlin : HasDerivAt (fun u : ℝ => -birth * (T - u)) birth s := by
        simpa only [id_eq, neg_mul, mul_neg, mul_one, neg_neg] using
          ((hasDerivAt_id s).const_sub T).const_mul (-birth)
      convert hlin.exp.sub (hasDerivAt_const s (Real.exp (-birth * T))) using 1
      ring
    have dp (s : ℝ) :
        HasDerivAt primitive (birth * (base s ^ j / (j.factorial : ℝ)) *
          Real.exp (-birth * (T - s))) s := by
      have h := ((db s).pow (j + 1)).div_const ((j + 1).factorial : ℝ)
      convert h using 1
      rw [Nat.factorial_succ, Nat.cast_mul, show j + 1 - 1 = j by omega]
      have hfact : (j.factorial : ℝ) ≠ 0 := by positivity
      have hsucc : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hfact, hsucc]
    have integral_eq := integral_eq_sub_of_hasDerivAt (fun s _ => dp s)
      (a := (0 : ℝ)) (b := U) (by
        apply Continuous.intervalIntegrable
        unfold base
        fun_prop)
    have hzero : primitive 0 = 0 := by simp [primitive, base, zero_pow (Nat.succ_ne_zero j)]
    rw [hzero, sub_zero] at integral_eq
    change _ = primitive U
    rw [← integral_eq, orderedMass, pow_succ, ← integral_const_mul]
    apply integral_congr
    intro s _
    simp only [daughterAlive, add_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
    rw [show birth ^ j * birth * (orderedMass birth 0 0 T m k j s *
          Real.exp (-birth * (T - s))) =
        birth * (birth ^ j * orderedMass birth 0 0 T m k j s) *
          Real.exp (-birth * (T - s)) by ring]
    rw [ih]

theorem no_loss_raw_maternal_closed_form (birth T : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    terminalMass birth 0 0 T j = Real.exp (-birth * T) *
      (1 - Real.exp (-birth * T)) ^ (j - 1) / ((j - 1).factorial : ℝ) := by
  have h : j ≠ 0 := by omega
  have hlost : (fun s => daughterLost birth 0 T s) = fun _ => 0 := by
    funext s
    simp [daughterLost]
  simp [terminalMass, h, killingWeight, hlost, mul_assoc]
  rw [ordered_no_loss]
  simp [mul_div_assoc]

/-- The ratio of successive fourth-moment-weighted Poisson terms. -/
def weightedPoissonRatio (mean : ℝ) (n : ℕ) : ℝ :=
  mean / ((n : ℝ) + 1) * (1 + 1 / ((n : ℝ) + 1)) ^ 4

private theorem weightedPoisson_succ (mean : ℝ) (n : ℕ) :
    weightedPoisson mean (n + 1) = weightedPoisson mean n * weightedPoissonRatio mean n := by
  unfold weightedPoisson poissonPoint weightedPoissonRatio
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ mean]
  push_cast
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hden, hfact]
  ring

private theorem weightedPoissonRatio_antitone {mean : ℝ} (hm : 0 ≤ mean) :
    Antitone (weightedPoissonRatio mean) := by
  intro m n h
  have hp : 0 < (m : ℝ) + 1 := by positivity
  have hmn : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact add_le_add_left (Nat.cast_le.mpr h) 1
  have hone := one_div_le_one_div_of_le hp hmn
  unfold weightedPoissonRatio
  exact mul_le_mul (div_le_div_of_nonneg_left hm hp hmn)
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hone 1) 4)
    (by positivity) (by positivity)

private theorem ratio_tail_bound {f : ℕ → ℝ} {ratio : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hstep : ∀ n, f (n + 1) ≤ f n * ratio)
    (hr0 : 0 ≤ ratio) (hr1 : ratio < 1) :
    (∑' n : ℕ, f n) ≤ f 0 / (1 - ratio) := by
  have hle (n : ℕ) : f n ≤ f 0 * ratio ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hstep n).trans (mul_le_mul_of_nonneg_right ih hr0)
  have hsum := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (f 0)
  have hfsum := Summable.of_nonneg_of_le hf hle hsum.summable
  simpa only [hsum.tsum_eq, div_eq_mul_inv] using
    Summable.tsum_le_tsum hle hfsum hsum.summable

/-- The omitted weighted Poisson mass is bounded by its first term times a geometric sum. -/
theorem weighted_truncation_bound {mean : ℝ} (hm : 0 ≤ mean) (K : ℕ)
    (hr : weightedPoissonRatio mean (K + 1) < 1) :
    (∑' n : ℕ, weightedPoisson mean (K + 1 + n)) ≤
      weightedPoisson mean (K + 1) / (1 - weightedPoissonRatio mean (K + 1)) := by
  have hpos (j : ℕ) : 0 ≤ weightedPoisson mean j := by
    unfold weightedPoisson poissonPoint
    positivity
  have hstep (n : ℕ) : weightedPoisson mean (K + 1 + (n + 1)) ≤
      weightedPoisson mean (K + 1 + n) * weightedPoissonRatio mean (K + 1) := by
    rw [← Nat.add_assoc, weightedPoisson_succ]
    exact mul_le_mul_of_nonneg_left
      (weightedPoissonRatio_antitone hm (Nat.le_add_right (K + 1) n)) (hpos _)
  simpa only [Nat.add_zero] using ratio_tail_bound
    (f := fun n => weightedPoisson mean (K + 1 + n))
    (fun n => hpos _) hstep (by unfold weightedPoissonRatio; positivity) hr

end MaternalHistory
