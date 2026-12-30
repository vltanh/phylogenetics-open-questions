module

public import SweepTracts.Threshold
public import SweepTracts.Bounds

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts


open Filter Topology

/-- `thm:limit` Uniform exponential contraction for the finite covariance. -/
theorem covariance_decay {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] (w : I → A → ℝ)
    (hn : ∀ i a, 0 ≤ w i a) (hw : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p : ℝ) (hp : mean (productLaw w) (score C) = p)
    (a b : ℝ) (hab : a ≤ b) :
    let c := neutralCov (productLaw w) C p (future w (centered C p))
    c b ≤ Real.exp (a-b) * c a := by
  dsimp only
  rw [covariance_series w hw,covariance_series w hw,Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  by_cases hj : J = ∅
  · simp [hj,level_mean,centered_mean _ _ _ (product_mass w hw) hp]
  rw [← mul_assoc,← Real.exp_add]
  have hj' : 1 ≤ (J.card:ℝ) := by
    exact_mod_cast (show 1 ≤ J.card from Finset.card_pos.mpr
      (Finset.ne_empty_iff_nonempty.mp hj))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
    (Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun i _ => hn i _)
      (sq_nonneg _))

/-- `thm:limit` Threshold at unbounded ancestral depth from uniform covariance estimates. -/
theorem root_threshold (c : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (q p α : ℝ)
    (hq : 0 < q) (hq' : q < 1) (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < α) (ha' : α < 1)
    (hc : ∀ J, Continuous (f J)) (h₀ : ∀ J, f J 0 = p*(1-p))
    (h : ∀ J d, |c d - f J d| ≤ 2*(1-q)^J)
    (hs : ∀ J a b, 0 ≤ a → a ≤ b → f J b ≤ Real.exp (a-b) * f J a)
    (hu : ∀ᶠ J in atTop, ∀ d > 0, f J d * (1-Real.exp (-d)) ≤ 12*q*Real.exp (-d)) :
    Continuous c ∧ (∃! d, 0 < d ∧ c d = α*p*(1-p)) ∧
      ∀ d > 0, c d = α*p*(1-p) → d ≤ 12*q/(α*p*(1-p)) := by
  have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hq'.le)
    (sub_lt_self 1 hq)).const_mul 2
  rw [mul_zero] at hm
  have ht : TendstoUniformly f c atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hm.eventually_lt_const hε] with J hJ d
    rw [Real.dist_eq]
    exact (h J d).trans_lt hJ
  have ht' := ht.continuous (Eventually.frequently (Eventually.of_forall hc))
  have he : c 0 = p*(1-p) :=
    tendsto_nhds_unique (ht.tendsto_at 0) (by simp [h₀])
  have hd (a b) (ha : 0 ≤ a) (hab : a ≤ b) : c b ≤ Real.exp (a-b)*c a :=
    le_of_tendsto_of_tendsto' (ht.tendsto_at b) ((ht.tendsto_at a).const_mul _)
      (fun J => hs J a b ha hab)
  refine ⟨ht',?_,fun d h₁ h₂ => threshold_bound q _ _ _ _ hp hp' ha
    (le_of_tendsto ((ht.tendsto_at d).mul_const _) (hu.mono fun _ hJ => hJ d h₁)) h₂⟩
  have ha₀ : 0 < -Real.log α := neg_pos.mpr (Real.log_neg ha ha')
  have ha₁ : α*p*(1-p) < c 0 := by
    rw [he]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left hp ha') (sub_pos.mpr hp')
  have ha₂ := hd 0 _ le_rfl ha₀.le
  rw [zero_sub,neg_neg,Real.exp_log ha,he,← mul_assoc] at ha₂
  obtain ⟨d,⟨hd₁,_⟩,hd₂⟩ := intermediate_value_Icc' ha₀.le ht'.continuousOn
    (show α*p*(1-p) ∈ Set.Icc (c (-Real.log α)) (c 0) from ⟨ha₂,ha₁.le⟩)
  have hd₃ : 0 < d := lt_of_le_of_ne hd₁ (fun e => ha₁.ne
    (hd₂.symm.trans (congrArg c e.symm)))
  have hne (a b : ℝ) (ha₀ : 0 < a) (hx : c a = α*p*(1-p)) (hy : c b = α*p*(1-p))
      (hab : a < b) : False := by
    have hh := hd _ _ ha₀.le hab.le
    rw [hx,hy] at hh
    exact (not_lt_of_ge hh) (mul_lt_of_lt_one_left
      (mul_pos (mul_pos ha hp) (sub_pos.mpr hp')) (Real.exp_lt_one_iff.mpr (sub_neg.mpr hab)))
  exact ⟨d,⟨hd₃,hd₂⟩,fun a h => le_antisymm (le_of_not_gt (hne d a hd₃ hd₂ h.2))
    (le_of_not_gt (hne a d h.1 h.2 hd₂))⟩

/-- `thm:limit` Convergence of mean reaches from compact coupling and geometric survival bounds. -/
theorem root_reach (S : ℝ → ℝ) (T : ℕ → ℝ → ℝ) (ζ : ℝ)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1)
    (hT : ∀ J, Measurable (T J)) (hS : Measurable S)
    (ht : ∀ d > 0, ∀ J, 0 ≤ T J d ∧ T J d ≤ (1-ζ)^⌊d⌋₊)
    (hc : ∀ d > 0, ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ J, |T J d - S d| ≤ r^J) :
    IntegrableOn S (Set.Ioi 0) ∧
      Tendsto (fun J => ∫ d in Set.Ioi 0, T J d) atTop (𝓝 (∫ d in Set.Ioi 0, S d)) := by
  let W (d : ℝ) := Real.exp ζ * Real.exp (-ζ*d)
  have hi : IntegrableOn W (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hζ) 0).const_mul _
  have hw (d : ℝ) : (1-ζ)^⌊d⌋₊ ≤ W d := by
    have h : 1-ζ ≤ Real.exp (-ζ) := by linarith only [Real.add_one_le_exp (-ζ)]
    refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hζ') h _) ?_
    unfold W
    rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one d).le hζ.le]
  have hb (J) (d : ℝ) (hd : 0 < d) : ‖T J d‖ ≤ W d := by
    rw [Real.norm_eq_abs,abs_of_nonneg (ht d hd J).1]
    exact (ht d hd J).2.trans (hw d)
  have hl (d : ℝ) (hd : 0 < d) : Tendsto (fun J => T J d) atTop (𝓝 (S d)) := by
    obtain ⟨r,hr,hr',he⟩ := hc d hd
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [Real.dist_eq]
    exact squeeze_zero (fun _ => abs_nonneg _) he (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')
  have ha := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))
  refine ⟨hi.mono' hS.aestronglyMeasurable ?_,
    tendsto_integral_of_dominated_convergence W (fun J => (hT J).aestronglyMeasurable)
      hi (fun J => ha.mono (fun d hd => hb J d hd)) (ha.mono fun d hd => hl d hd)⟩
  exact ha.mono fun d hd => le_of_tendsto (hl d hd).norm (Eventually.of_forall
    fun J => hb J d hd)

end SweepTracts
