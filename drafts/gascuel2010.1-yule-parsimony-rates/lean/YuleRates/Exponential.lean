module
public import YuleRates.Damped
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma homogeneous_bound (a f : ℝ → ℝ) (c T u : ℝ) (hc : 0 < c) (hu : T ≤ u)
    (hf : ∀ t ≥ T, HasDerivAt f (-a t*f t) t) (ha : ∀ t ≥ T, c ≤ a t) :
    |f u| ≤ |f T| * Real.exp (-c*(u-T)) := by
  by_contra! hn
  let D := c*(|f u|-|f T| * Real.exp (-c*(u-T)))/2
  have hD : 0 < D := by dsimp [D]; positivity
  have hh := damped_bound a (fun _ => 0) f c D T u hc hD hu
    (fun t ht => by simpa only [add_zero] using hf t ht) ha (fun _ _ => by simpa using hD)
  have heq : D/c = (|f u|-|f T| * Real.exp (-c*(u-T)))/2 := by
    dsimp [D]
    field_simp
  rw [heq] at hh
  linarith

lemma exp_weight_deriv (f : ℝ → ℝ) (f' d T t : ℝ) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => f s*Real.exp (d*(s-T)))
      ((f'+d*f t)*Real.exp (d*(t-T))) t := by
  have hlin : HasDerivAt (fun s : ℝ => d*(s-T)) d t := by
    convert ((hasDerivAt_id t).sub_const T).const_smul d using 1 <;> first | rfl | simp [smul_eq_mul]
  convert hf.mul hlin.exp using 1 <;> first | rfl | ring

lemma exponential_forcing_bound (a b f : ℝ → ℝ) (c d B T : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hB : 0 ≤ B)
    (hf : ∀ t ≥ T, HasDerivAt f (-a t*f t+b t) t)
    (ha : ∀ t ≥ T, c ≤ a t)
    (hb : ∀ t ≥ T, |b t| ≤ B*Real.exp (-d*(t-T))) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      ∀ u ≥ T, |f u| ≤ M*Real.exp (-δ*(u-T)) := by
  let δ := min c d/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδc : δ ≤ c/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδd : δ ≤ d := by
    have hh : min c d ≤ d := min_le_right _ _
    dsimp [δ]
    linarith
  let F : ℝ → ℝ := fun t => f t*Real.exp (δ*(t-T))
  let A : ℝ → ℝ := fun t => a t-δ
  let H : ℝ → ℝ := fun t => b t*Real.exp (δ*(t-T))
  have hF : ∀ t ≥ T, HasDerivAt F (-A t*F t+H t) t := by
    intro t ht
    convert exp_weight_deriv f _ δ T t (hf t ht) using 1 <;>
      first | rfl | (dsimp only [A,F,H]; ring)
  have hA : ∀ t ≥ T, c/2 ≤ A t := by
    intro t ht
    have hh := ha t ht
    dsimp only [A]
    linarith
  have hH : ∀ t ≥ T, |H t| < B+1 := by
    intro t ht
    have h1 : Real.exp (-d*(t-T))*Real.exp (δ*(t-T)) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.2
      nlinarith
    have h2 := mul_le_mul_of_nonneg_right (hb t ht) (Real.exp_pos (δ*(t-T))).le
    have h3 := mul_le_mul_of_nonneg_left h1 hB
    dsimp only [H]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    nlinarith
  let M := |f T|+(B+1)/(c/2)
  have hM : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) (div_pos (by linarith) (half_pos hc))
  refine ⟨M,δ,hM,hδ,?_⟩
  intro u hu
  have hh := damped_bound A H F (c/2) (B+1) T u (half_pos hc) (by linarith) hu hF hA hH
  have he : Real.exp (-(c/2)*(u-T)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hF0 : |F T| = |f T| := by simp [F]
  rw [hF0] at hh
  have hmul : |f T| * Real.exp (-(c/2)*(u-T)) ≤ |f T| := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he (abs_nonneg (f T))
  have hbound : |f u| * Real.exp (δ*(u-T)) ≤ M := by
    dsimp only [F] at hh
    rw [abs_mul,abs_of_pos (Real.exp_pos _)] at hh
    dsimp only [M]
    linarith
  have hp := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-δ*(u-T))).le
  have heq : Real.exp (δ*(u-T))*Real.exp (-δ*(u-T)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  simpa only [mul_assoc,heq,mul_one] using hp

end YuleRates
