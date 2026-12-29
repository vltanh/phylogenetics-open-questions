module

public import ClusterCuts.Sharp
public import ClusterCuts.Rounded

@[expose] public noncomputable section

namespace ClusterCuts

open Finset Filter Real
open scoped Topology

private lemma zero_scale (x y : ℕ → ℝ) (C : ℝ)
    (h : Tendsto x atTop (𝓝 0)) (b : ∀ᶠ m in atTop, |y m| ≤ C) :
    Tendsto (fun m => x m * y m) atTop (𝓝 0) := by
  apply h.zero_mul_isBoundedUnder_le
  refine ⟨C, ?_⟩
  simpa only [eventually_map, Function.comp_apply, norm_eq_abs] using b

private lemma tail_round (n : ℕ) (p t : ℝ) (ht : 0 ≤ t) :
    binTail n p (⌊t⌋₊ : ℕ) = binTail n p t := by
  unfold binTail
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,Nat.cast_le,Nat.le_floor_iff ht]

theorem rounded_mean (c a C : ℝ) (k : ℕ → ℝ) (hc : 0 < c) (ha : c < a)
    (root : degreeRate c a = 1)
    (bounded : ∀ᶠ m in atTop, |k m - (c * log (m : ℝ) +
      (1 / (2 * log (a / c))) * log (log (m : ℝ)))| ≤ C) :
    Tendsto (fun m : ℕ => exp (-((m:ℝ) * binTail (m-1) (a * log (m:ℝ)/m) (k m))) -
      exp (-(a/(a-c) / √(2*π*c) * (a/c)^((⌊k m⌋₊:ℝ) - c*log m -
        (1/(2*log (a/c)))*log (log m))))) atTop (𝓝 0) := by
  let β := 1 / (2 * log (a/c))
  let A := a/(a-c) / √(2*π*c)
  let q (m : ℕ) := binTail (m-1) (a * log m / m) (k m)
  let z (m : ℕ) := (⌊k m⌋₊:ℝ) - c*log m - β*log (log m)
  let r (m : ℕ) := (a/c)^z m
  have ac := hc.trans ha
  have hR := (one_lt_div hc).mpr ha
  have hl := log_pos hR
  have beta : β * log (a/c) = 1/2 := by unfold β; field_simp
  have kp : ∀ᶠ m in atTop, 0 ≤ k m := by
    filter_upwards [(window_ratio c β C k bounded).eventually (lt_mem_nhds hc),
      logNatTop.eventually (eventually_gt_atTop 0)] with m h hL
    simpa using ((lt_div_iff₀ hL).mp h).le
  have shift : ∀ᶠ m in atTop,
      |(⌊k m⌋₊:ℝ) - (c * log m + β*log (log m))| ≤ C+1 := by
    filter_upwards [kp,bounded] with m h hb
    rw [abs_le] at hb ⊢
    unfold β
    constructor <;> linarith [Nat.floor_le h,Nat.lt_floor_add_one (k m)]
  have t := rounded_tail a c β hc ha root beta (fun m => ⌊k m⌋₊) ⟨C+1,shift⟩
  have lim : Tendsto (fun m : ℕ => m*q m/r m) atTop (𝓝 A) := by
    apply t.congr'
    filter_upwards [kp] with m hm
    rw [tail_round _ _ _ hm]
  have e := (tendsto_const_nhds (x := A)).sub lim
  rw [sub_self] at e
  have delta : Tendsto (fun m : ℕ => A*r m - m*q m) atTop (𝓝 0) := by
    have small := zero_scale _ r ((a/c)^(C+1)) e (by
      filter_upwards [shift] with m hm
      unfold r z
      rw [abs_of_pos (by positivity)]
      apply rpow_le_rpow_of_exponent_le hR.le
      linarith [(abs_le.mp hm).2])
    apply small.congr
    intro m
    have rp : 0 < r m := by unfold r; positivity
    rw [sub_mul,div_mul_cancel₀ _ rp.ne']
  have zero := ((Real.continuous_exp.tendsto _).comp delta).sub_const 1
  rw [exp_zero,sub_self] at zero
  have fin := zero_scale _ (fun m => exp (-(A*r m))) 1 zero (by
    filter_upwards with m
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    have h := sub_pos.mpr ha
    unfold A r
    exact neg_nonpos.mpr (by positivity))
  apply fin.congr
  intro m
  simp only [Function.comp_apply,sub_mul,one_mul,← exp_add]
  rw [show A*r m - m*q m + -(A*r m) = -(m*q m) by ring]

theorem er_rounded_boundary (c a C : ℝ) (k : ℕ → ℝ) (hc : 0 < c) (ha : c < a)
    (root : degreeRate c a = 1)
    (bounded : ∀ᶠ m in atTop, |k m - (c * log (m : ℝ) +
      (1 / (2 * log (a / c))) * log (log (m : ℝ)))| ≤ C) :
    Tendsto (fun m : ℕ => erProbability m a (k m) -
      exp (-(a/(a-c) / √(2*π*c) * (a/c)^((⌊k m⌋₊:ℝ) - c*log m -
        (1/(2*log (a/c)))*log (log m))))) atTop (𝓝 0) := by
  have h := (er_rounded c a C k hc ha root bounded).add (rounded_mean c a C k hc ha root bounded)
  simpa only [sub_add_sub_cancel,add_zero] using h

end ClusterCuts
