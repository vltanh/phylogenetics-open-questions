module

public import CriticalCensus.Translate
public import CriticalCensus.Composition

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem covariance_symm {d : ℕ} (M : Channel (d+1)) (π : Vec (d+1)) :
    (innovation M π).transpose = innovation M π := by
  ext i j
  simp only [Matrix.transpose_apply, innovation]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : i = j
  · subst i; rfl
  · simp [h, Ne.symm h, mul_comm]

def GaussianRules {d : ℕ} (B W : Channel d) (H : ℕ) (C : ℝ) : Prop :=
  (∀ r, H ≤ r → ∀ f, box f → Measurable f → box (transition B W r f)) ∧
  (∀ h ≥ H, ∀ r ≥ H, ∀ f, box f → Measurable f →
    transition B W h (transition B W r f) = transition B W (h+r) f) ∧
  (∀ K : ℝ, 0 < K → leverage B W H K → ∀ r ≥ H, ∀ f, box f → Measurable f →
    quadraticError (C * K / ((r:ℝ)+1)) (transition B W r f)) ∧
  (∀ K : ℝ, 0 < K → leverage B W H K → ∀ r ≥ H, ∀ f, box f → Measurable f → ∀ x y,
    |transition B W r f x - transition B W r f y| ≤
       C * Real.sqrt K * ‖x - y‖ / Real.sqrt ((r:ℝ)+1))

private theorem gramian_split {d : ℕ} (B W : Channel d) (h r : ℕ) :
    gramian B W (h+r) = gramian B W r + (B^r).transpose * gramian B W h * B^r := by
  unfold gramian
  rw [Nat.add_comm h r, Finset.sum_range_add, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_comm r k, pow_add, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem caloric_box {d H r : ℕ} {B W : Channel d} (hd : 0 < d) (hH : 0 < H)
    (hs : W.transpose = W) (ho : observed B W H) (hr : H ≤ r)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) : box (transition B W r f) := by
  intro x
  unfold transition
  rw [ite_eq_right (by omega : r ≠ 0)]
  exact average_box hd (gramian_posDef hs ho hr) hf hm _

private theorem transition_comp {d H h r : ℕ} {B W : Channel d} (hd : 0 < d) (hH : 0 < H)
    (hs : W.transpose = W) (ho : observed B W H) (hh : H ≤ h) (hr : H ≤ r)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) :
    transition B W h (transition B W r f) = transition B W (h+r) f := by
  funext x
  have he : gramian B W (h+r) = gramian B W r +
      (B^r).transpose * gramian B W h * (B^r).transpose.transpose := by
    rw [Matrix.transpose_transpose, gramian_split]
  have h1 : h ≠ 0 := by omega
  have h2 : r ≠ 0 := by omega
  have h3 : h+r ≠ 0 := by omega
  have hep : transition B W r f = fun y => average (gramian B W r) f ((B^r).transpose.mulVec y) := by
    funext y; simp only [transition, ite_eq_right h2]
  rw [hep]
  simp only [transition, ite_eq_right h1, ite_eq_right h3]
  rw [compose_average (B^r).transpose hd (gramian_posDef hs ho hh)
    (gramian_posDef hs ho hr) (gramian_posDef hs ho (by omega)) he f hf hm,
    pow_add, Matrix.transpose_mul, Matrix.mulVec_mulVec]

private theorem gradient_bound {d : ℕ} {g : Vec d → ℝ} (hb : box g) {s : ℝ}
    (hs : 0 < s) (he : quadraticError (s^2) g) (x y : Vec d) :
    |g x - g y| ≤ 3 * s * ‖x-y‖ := by
  by_cases h : x = y
  · subst x; simp
  let w := x-y
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨u,hu⟩ := he y
  rcases le_or_gt (s * ‖w‖) 1 with hsmall | hbig
  · let t := 1 / (s * ‖w‖)
    have ht : 0 < t := by unfold t; positivity
    have htw : t * s * ‖w‖ = 1 := by unfold t; field_simp
    have hscale := (abs_le.mp (hu (t • w)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, dotProduct_smul, smul_eq_mul,
      show s^2 * (t * ‖w‖)^2 = 1 by rw [← mul_pow, ← mul_assoc, mul_comm s t, htw, one_pow]] at hscale
    have ha : |t * dotProduct u w| ≤ 2 := by
      have ⟨hlo,hhi⟩ := hb (y+t • w)
      have ⟨hlo',hhi'⟩ := hb y
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos ht] at ha
    have hd : |dotProduct u w| ≤ 2 * s * ‖w‖ :=
      le_of_mul_le_mul_left (by linarith only [ha, htw]) ht
    have hlin := hu w
    rw [show y + w = x by unfold w; abel] at hlin
    have hq : s^2 * ‖w‖^2 ≤ s * ‖w‖ := by
      rw [← mul_pow]
      rw [sq]; exact mul_le_of_le_one_right (by positivity) hsmall
    change _ ≤ 3 * s * ‖w‖
    linarith only [hd, hlin, hq, abs_sub_abs_le_abs_sub (g x - g y) (dotProduct u w)]
  · have ⟨hx,hx'⟩ := hb x
    have ⟨hy,hy'⟩ := hb y
    change _ ≤ 3 * s * ‖w‖
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem transition_quadratic {d H r : ℕ} {B W : Channel d}
    (hd : 0 < d) (hH : 0 < H) (hs : W.transpose = W) (ho : observed B W H)
    {K : ℝ} (hk : 0 < K) (hl : leverage B W H K) (hr : H ≤ r)
    (f : Vec d → ℝ) (hf : box f) (hm : Measurable f) :
    quadraticError ((d:ℝ)^2 * K / ((r:ℝ)+1)) (transition B W r f) := by
  intro x
  obtain ⟨u,hu⟩ := gaussian_remainder hd (gramian_posDef hs ho hr) f hf hm
    ((B^r).transpose.mulVec x)
  refine ⟨(B^r).mulVec u, fun w => ?_⟩
  simp only [transition, ite_eq_right (by omega : r ≠ 0), Matrix.mulVec_add]
  have eq : dotProduct ((B^r).mulVec u) w = dotProduct u ((B^r).transpose.mulVec w) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [eq]
  refine (hu _).trans ?_
  linarith only [leverage_shift hk hl hs ho hr w, show
    0 ≤ (d:ℝ)^2 * K / ((r:ℝ)+1) * ‖w‖^2 by positivity]

/-- **Lemma 11** (`lem:smooth`). Gaussian transition, quadratic and Lipschitz estimates under the energy bound. -/
theorem gaussian_rules {d H : ℕ} {B W : Channel d} (hd : 0 < d)
    (hH : 0 < H) (hs : W.transpose = W) (ho : observed B W H) :
    ∃ D : ℝ, 0 < D ∧ GaussianRules B W H D := by
  let D := (d:ℝ)^2 + 3*d
  refine ⟨D, by unfold D; positivity, ?_, ?_, ?_, ?_⟩
  · exact fun _ hr => caloric_box hd hH hs ho hr
  · exact fun _ hh _ hr => transition_comp hd hH hs ho hh hr
  · intro K hk hl r hr f hf hm x
    obtain ⟨u, hu⟩ := transition_quadratic hd hH hs ho hk hl hr f hf hm x
    refine ⟨u, fun w => (hu w).trans ?_⟩
    have e : (d:ℝ)^2 ≤ D := le_add_of_nonneg_right (by positivity)
    gcongr
  · intro K hk hl r hr f hf hm x y
    let s := d * Real.sqrt K / Real.sqrt ((r:ℝ)+1)
    have he : s^2 = (d:ℝ)^2 * K / ((r:ℝ)+1) := by
      unfold s; rw [div_pow, mul_pow, Real.sq_sqrt hk.le, Real.sq_sqrt (by positivity)]
    have hq := transition_quadratic hd hH hs ho hk hl hr f hf hm
    rw [← he] at hq
    refine (gradient_bound (caloric_box hd hH hs ho hr f hf hm)
      (by unfold s; positivity) hq x y).trans ?_
    have e : 3 * (d:ℝ) ≤ D := le_add_of_nonneg_left (sq_nonneg _)
    unfold s
    calc
      _ = 3 * (d:ℝ) * Real.sqrt K * ‖x-y‖ / Real.sqrt ((r:ℝ)+1) := by ring
      _ ≤ _ := by gcongr

end CriticalCensus
