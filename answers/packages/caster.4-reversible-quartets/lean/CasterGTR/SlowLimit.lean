module

public import CasterGTR.Limit
import Mathlib.Tactic.FieldSimp

/-! # The limiting star on a sequence of binary species quartets

The two internodes have unit coalescent duration. The middle divergence
is at n+2 and the common ancestral substitution rate is g/(n+2).
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Phylogenetics CasterGTR.History
namespace CasterGTR.Speed

def rate (n : ℕ) (g : ℝ) := g / ((n : ℝ) + 2)

def experiment (v : Leaves → ℝ) (g : ℝ) (n : ℕ) : Sample Draw :=
  sample true 3 (fun i => rate n g * v i) (rate n g) ((n : ℝ)+2) 1

def scaled (v : Leaves → ℝ) (g r : ℝ) (a : Draw) : Raw :=
  let s := fun i => if i = (3 : Leaves) then (g+r)*v i else
    if i = mate 3 0 then g*v i else (g-r)*v i + r * min a.1 1
  if a.1 < 1 then finish 3 0 s (r*(1-a.1)) r 1 a.2.2.1 a.2.2.2.2
  else boundary 3 s r 1 a.2

theorem scaled_exact (v : Leaves → ℝ) (g : ℝ) (n : ℕ) (a : Draw) :
    draw true 3 (fun i => rate n g * v i) (rate n g) ((n : ℝ)+2) 1
      (width ((n : ℝ)+2) n) a = scaled v g (rate n g) a := by
  have h : width ((n : ℝ)+2) n = 1 := div_self (by positivity)
  have hr : rate n g * ((n : ℝ)+2) = g := div_mul_cancel₀ _ (by positivity)
  have hx (i) : rate n g * v i * ((n : ℝ)+2+1) = (g+rate n g) * v i := by
    rw [mul_right_comm, mul_add,hr,mul_one]
  have hy (i) : rate n g * v i * ((n : ℝ)+2) = g * v i := by
    rw [mul_right_comm, hr]
  have hz (i) : rate n g * v i * ((n : ℝ)+2-1) = (g-rate n g) * v i := by
    rw [mul_right_comm, mul_sub,hr,mul_one]
  simp only [draw, scaled, ite_true, h, hx, hy, hz]

theorem scaled_zero (v : Leaves → ℝ) (g : ℝ) (a : Draw) :
    (scaled v g 0 a).2 = (fun i => g * v i, 0) := by
  unfold scaled boundary finish lastFour lastThree attach shift ingroup
  dsimp only
  split_ifs <;> simp [funext_iff]

@[local fun_prop] private theorem continuous_fixed_ite {p : Prop} [Decidable p]
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun r => if p then f r else g r) := by
  by_cases h : p <;> simp [h,hf,hg]

theorem scaled_continuous (v : Leaves → ℝ) (g : ℝ) (a : Draw) :
    Continuous fun r => scaled v g r a := by
  unfold scaled boundary finish lastFour lastThree attach shift ingroup
  dsimp only
  split <;> split <;> first | fun_prop | (split <;> fun_prop)

variable {α : Type*} [Fintype α] [DecidableEq α] {π : α → ℝ} {Q : Matrix α α ℝ}

private theorem scales_exact {v : Leaves → ℝ} (hv : ∀ i, 0 < v i) {g : ℝ} (hg : 0 < g) :
    ∀ᵐ a ∂law, ∀ n, let t := (experiment v g n).gene n a
      (t.split,t.tips,t.edge) = scaled v g (rate n g) a := by
  refine ae_all_iff.mpr fun n => ?_
  have hpos : 0 < rate n g := div_pos hg (by positivity)
  filter_upwards [sample_exact true 3 (fun i => rate n g * v i) (rate n g) (n+2) 1
    (fun i => mul_pos hpos (hv i)) hpos (by positivity) zero_lt_one] with a ha
  exact (ha n).trans (scaled_exact v g n a)

private theorem star_draw (hπ : ∀ i, 0 < π i) (hr : IsReversible π Q)
    {v : Leaves → ℝ} (hv : ∀ i, 0 < v i) {g : ℝ} (hg : 0 < g)
    (W : Pattern α → ℝ) :
    ∀ᵐ a ∂law, Tendsto (fun n => let t := (experiment v g n).gene n a
      patternMean π Q W t.split t.tips t.edge) atTop
      (𝓝 (patternMean π Q W 0 (fun i => g * v i) 0)) := by
  let D := patternMean π Q W
  have hc : Continuous (evaluate D) :=
    continuous_prod_of_discrete_left.mpr (fun q => pattern_continuous π Q W q)
  have ht : Tendsto (fun n => rate n g) atTop (𝓝 0) := width_limit g
  filter_upwards [scales_exact hv hg] with a ha
  have hm := ((hc.comp (scaled_continuous v g a)).tendsto 0).comp ht
  have h0 : evaluate D (scaled v g 0 a) = D 0 (fun i => g*v i) 0 := by
    rw [evaluate,scaled_zero]
    exact star_eq hπ hr W _ _
  change Tendsto (fun n => evaluate D (scaled v g (rate n g) a)) atTop
    (𝓝 (evaluate D (scaled v g 0 a))) at hm
  rw [h0] at hm
  refine hm.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [evaluate]
  rw [← ha n]

set_option maxHeartbeats 450000 in
/-- Paper `lem:star`. -/
theorem tends_star (hπ : ∀ i, 0 < π i) (hn : ∑ i, π i = 1)
    (hQ : IsRateMatrix Q) (hr : IsReversible π Q)
    {v : Leaves → ℝ} (hv : ∀ i, 0 < v i) {g : ℝ} (hg : 0 < g)
    (W : Pattern α → ℝ) :
    Tendsto (fun n => (experiment v g n).mean law (patternMean π Q W) n) atTop
      (𝓝 (patternMean π Q W 0 (fun i => g * v i) 0)) := by
  let D := patternMean π Q W
  have hf : (∫ _ : Draw, D 0 (fun i => g * v i) 0 ∂law) = D 0 (fun i => g * v i) 0 := by simp
  change Tendsto _ _ (𝓝 (D 0 (fun i => g * v i) 0))
  rw [← hf]
  unfold Sample.mean
  refine tendsto_integral_of_dominated_convergence (fun _ => ∑ z, |W z|)
    (fun n => (measurable_eval _ (pattern_continuous π Q W) (experiment v g n) n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun a => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact pattern_bounded hπ hn hQ W _ ((experiment v g n).gene n a).tips_nonneg
      ((experiment v g n).gene n a).edge_pos.le
  exact star_draw hπ hr hv hg W

end CasterGTR.Speed
