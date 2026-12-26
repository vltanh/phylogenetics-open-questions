import SegmentLDA.Bounds

/-! Exact finite-sample algebra for the open-book nonattainment construction.
The metric/first-derivative bridge is a manuscript argument, not a hidden axiom.
All sums below are over the distinct support locations, with their actual
class multiplicities used as weights. -/
namespace SegmentLDA
open scoped BigOperators

theorem weighted_scatter_expansion {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (m : ℝ) :
    (∑ i, w i * (f i - m)^2) =
      (∑ i, w i * f i^2) - 2*m*(∑ i, w i*f i) + m^2*(∑ i, w i) := by
  calc
    _ = ∑ i, (w i*f i^2 - (2*m)*(w i*f i) + m^2*w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem balanced_scatter_decomposition {ι : Type*} [Fintype ι]
    (a b f : ι → ℝ) (N mA mB : ℝ)
    (ha : ∑ i, a i = N) (hb : ∑ i, b i = N)
    (haF : ∑ i, a i*f i = N*mA) (hbF : ∑ i, b i*f i = N*mB) :
    (∑ i, (a i+b i)*(f i-(mA+mB)/2)^2) =
      (∑ i, a i*(f i-mA)^2) + (∑ i, b i*(f i-mB)^2) +
        (N/2)*(mA-mB)^2 := by
  rw [weighted_scatter_expansion, weighted_scatter_expansion,
    weighted_scatter_expansion]
  simp only [add_mul, Finset.sum_add_distrib, ha, hb, haF, hbF]
  ring

theorem regression_energy_identity {ι : Type*} [Fintype ι]
    (s g : ι → ℝ) (t : ℝ) :
    (∑ i, (g i-t*s i)^2) =
      (∑ i, g i^2) - 2*t*(∑ i, s i*g i) + t^2*(∑ i, s i^2) := by
  calc
    _ = ∑ i, (g i^2 - (2*t)*(s i*g i) + t^2*s i^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Equality in the exact Cauchy bound forces an affine-radius statistic. -/
theorem regression_equality_rigid {ι : Type*} [Fintype ι]
    (s g : ι → ℝ) (R : ℝ) (hR : 0 < R)
    (hs : ∑ i, s i^2 = R)
    (heq : (∑ i, s i*g i)^2 = R*(∑ i, g i^2)) :
    ∀ i, g i = ((∑ j, s j*g j)/R)*s i := by
  let S := ∑ i, s i*g i
  let t := S/R
  have henergy := regression_energy_identity s g t
  rw [hs] at henergy
  have hscaled : R*(∑ i, (g i-t*s i)^2) =
      R*(∑ i, g i^2)-S^2 := by
    rw [henergy]
    dsimp [t, S]
    field_simp [ne_of_gt hR]
    ring
  have hzero : (∑ i, (g i-t*s i)^2) = 0 := by
    have hh : S^2 = R*(∑ i, g i^2) := heq
    rw [hh] at hscaled
    exact (mul_eq_zero.mp (by simpa using hscaled)).resolve_left (ne_of_gt hR)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ (Finset.univ : Finset ι)) => sq_nonneg (g i-t*s i))).mp hzero
  intro i
  have hi := hz i (Finset.mem_univ i)
  have hlin : g i-t*s i = 0 := (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp hi
  dsimp [t, S] at hlin
  linarith

/-- This algebraic implication is used with the actual pooled-scatter identity. -/
theorem pooled_fisher_bound (d C T D : ℝ) (hd : 0 < d) (hD : 0 < D)
    (hcs : 135*d*C^2 ≤ T) (hpool : T = D+30*d*C^2) :
    C^2/D ≤ 1/(105*d) := by
  have hden : 0 < 105*d := by positivity
  apply (div_le_div_iff₀ hD hden).2
  nlinarith

theorem pooled_fisher_equality (d C T D : ℝ) (hd : 0 < d) (hD : 0 < D)
    (hpool : T = D+30*d*C^2) (heq : C^2/D = 1/(105*d)) :
    T = 135*d*C^2 ∧ C ≠ 0 := by
  have hden : 0 < 105*d := by positivity
  have hc : C^2*(105*d) = D := by
    have h := (div_eq_div_iff (ne_of_gt hD) (ne_of_gt hden)).mp heq
    simpa only [one_mul] using h
  constructor
  · nlinarith
  · intro hz
    rw [hz] at hc
    norm_num at hc
    linarith

/-- Universal bound for the actual two weighted class scatters. The moment
conditions are verified for every dimension by fixture_radius_moments below. -/
theorem radius_fisher_bound {ι : Type*} [Fintype ι]
    (r f : ι → ℝ) (d mA mB : ℝ) (hd : 0 < d)
    (ha : ∑ i, r i = 60*d) (hb : ∑ i, (6-r i) = 60*d)
    (hcenter : ∑ i, (r i-3) = 0) (hsquare : ∑ i, (r i-3)^2 = 40*d)
    (haF : ∑ i, r i*f i = (60*d)*mA)
    (hbF : ∑ i, (6-r i)*f i = (60*d)*mB)
    (hD : 0 < (∑ i, r i*(f i-mA)^2) + (∑ i, (6-r i)*(f i-mB)^2)) :
    (mA-mB)^2 / ((∑ i, r i*(f i-mA)^2) +
      (∑ i, (6-r i)*(f i-mB)^2)) ≤ 1/(105*d) := by
  let μ := (mA+mB)/2
  let S := ∑ i, (r i-3)*(f i-μ)
  let Q := ∑ i, (f i-μ)^2
  have hS : S = (30*d)*(mA-mB) := by
    have hi : ∀ i, (r i-3)*(f i-μ) =
        (r i*f i - (6-r i)*f i)/2 - μ*(r i-3) := by
      intro i
      ring
    calc
      S = ∑ i, ((r i*f i - (6-r i)*f i)/2 - μ*(r i-3)) := by
        exact Finset.sum_congr rfl (fun i _ => hi i)
      _ = ((∑ i, r i*f i)-(∑ i, (6-r i)*f i))/2 - μ*(∑ i, (r i-3)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_sub_distrib]
      _ = (30*d)*(mA-mB) := by rw [haF, hbF, hcenter]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => r i-3) (fun i => f i-μ)
  change S^2 ≤ (∑ i, (r i-3)^2)*Q at hcs
  rw [hsquare, hS] at hcs
  have hcs' : 135*d*(mA-mB)^2 ≤ 6*Q := by
    have hp : 0 < (20*d/3) := by positivity
    have hm : (20*d/3)*(135*d*(mA-mB)^2) ≤ (20*d/3)*(6*Q) := by
      nlinarith
    exact (mul_le_mul_iff_right₀ hp).mp hm
  have hpool := balanced_scatter_decomposition r (fun i => 6-r i) f
    (60*d) mA mB ha hb haF hbF
  have hleft : (∑ i, (r i+(6-r i))*(f i-(mA+mB)/2)^2) = 6*Q := by
    dsimp [Q, μ]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hleft] at hpool
  apply pooled_fisher_bound d (mA-mB) (6*Q) _ hd hD hcs'
  convert hpool using 1 <;> ring

/-- The actual finite support has four d locations at each of five radii. -/
theorem fixture_radius_moments (d : ℕ) :
    (∑ i : Fin 5 × Fin (4*d), ((i.1.val : ℝ)+1)) = 60*(d:ℝ) ∧
    (∑ i : Fin 5 × Fin (4*d), (6-((i.1.val : ℝ)+1))) = 60*(d:ℝ) ∧
    (∑ i : Fin 5 × Fin (4*d), (((i.1.val : ℝ)+1)-3)) = 0 ∧
    (∑ i : Fin 5 × Fin (4*d), (((i.1.val : ℝ)+1)-3)^2) = 40*(d:ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Fintype.sum_prod_type] <;>
    norm_num [Fin.sum_univ_succ, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul] <;> ring

/-- Explicit interior-projection certificate on the unused page. -/
theorem escaping_projection_parameter (r z ε : ℝ)
    (hr : 1 ≤ r) (hr5 : r ≤ 5) (hz : -1 ≤ z) (hz1 : z ≤ 1)
    (hε : 0 < ε) (hε1 : ε < 1) :
    0 < (r+ε*z)/(1+ε^2) ∧ (r+ε*z)/(1+ε^2) < 6/(1+ε^2) ∧
      4 < 10-6/(1+ε^2) := by
  have hden : 0 < 1+ε^2 := by nlinarith [sq_nonneg ε]
  have hlo : -ε ≤ ε*z := by
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hz hε.le
  have hhi : ε*z ≤ ε := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz1 hε.le
  refine ⟨div_pos (by linarith) hden, ?_, ?_⟩
  · exact (div_lt_div_iff_of_pos_right hden).2 (by linarith)
  · have hfrac : 6/(1+ε^2) < 6 := by
      apply (div_lt_iff₀ hden).2
      nlinarith [pow_pos hε 2]
    linarith

theorem escaping_score_identity (d ε : ℝ) (hd : 0 < d) :
    ((4/3:ℝ)^2) / (560*d/3+120*ε^2) = 16/(1680*d+1080*ε^2) := by
  have h1 : 0 < 560*d/3+120*ε^2 := by positivity
  have h2 : 0 < 1680*d+1080*ε^2 := by positivity
  field_simp [ne_of_gt h1, ne_of_gt h2]
  ring

theorem escaping_score_gap (d ε : ℝ) (hd : 0 < d) :
    1/(105*d)-16/(1680*d+1080*ε^2) =
      (1080*ε^2)/((105*d)*(1680*d+1080*ε^2)) := by
  have h1 : 0 < 105*d := by positivity
  have h2 : 0 < 1680*d+1080*ε^2 := by positivity
  field_simp [ne_of_gt h1, ne_of_gt h2]
  ring

theorem escaping_score_tendsto (d : ℝ) (hd : 0 < d) :
    Filter.Tendsto (fun ε : ℝ => 16/(1680*d+1080*ε^2))
      (nhds 0) (nhds (1/(105*d))) := by
  have hc : ContinuousAt (fun ε : ℝ => 16/(1680*d+1080*ε^2)) 0 := by
    apply ContinuousAt.div continuousAt_const
    · exact continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))
    · change (1680*d+1080*(0:ℝ)^2) ≠ 0
      positivity
  have hlim : (16:ℝ)/(1680*d+1080*(0:ℝ)^2) = 1/(105*d) := by
    field_simp [ne_of_gt hd]
    ring
  simpa only [hlim] using hc.tendsto

/-- Subtracting the two interior first-order equations kills each spine velocity. -/
theorem opposite_noise_forces_zero_velocity (v a c : ℝ)
    (hplus : 2*(a-v)+c = 0) (hminus : 2*(a+v)+c = 0) : v = 0 := by
  linarith

end SegmentLDA
