module
public import RelativeBlocks.Input
public import RelativeBlocks.Limit

@[expose] public noncomputable section
open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter
namespace RelativeBlocksProof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


lemma log_scale {x y d : ℕ} (_hy : 0 < y) (h : x ≤ 2^d * y) :
    Nat.log 2 x ≤ Nat.log 2 y + d := by
  have u := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) y)
    (by positivity : 0 < 2^d)
  rw [← pow_add] at u
  by_cases hx : x = 0
  · simp [hx]
  have := Nat.log_lt_of_lt_pow hx (h.trans_lt u)
  omega

/-- `lem:bins` Unknown scale within fixed multiplicative bounds gives a finite grid. -/
theorem grid_membership (ℓ : ℕ → Ω → ℕ) (m : ℝ) (hm : 0 < m)
    (hl : Tendsto (fun p : ℕ × Ω => (ℓ p.1 p.2 : ℝ) / p.1) (highProb μ) (𝓝 m)) :
    ∃ d, ∀ᶠ p in highProb μ, binsFor (ℓ p.1 p.2) ∈ gridSet d p.1 := by
  obtain ⟨d,hd⟩ := (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually (eventually_gt_atTop (max m (1/m))) |>.exists
  obtain ⟨a,b⟩ := max_lt_iff.mp hd
  have c : 1 / (2:ℝ)^d < m := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hm).mp b
  refine ⟨d,?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds c), hl.eventually (gt_mem_nhds a),
    (highProb_fst μ).eventually (eventually_gt_atTop 0)] with p low up pos
  change 0 < p.1 at pos
  have pp : 0 < (p.1:ℝ) := by positivity
  change (1:ℝ) / 2^d < (ℓ p.1 p.2 : ℝ)/p.1 at low
  change (ℓ p.1 p.2 : ℝ)/p.1 < (2:ℝ)^d at up
  have h₁ : p.1 < 2^d * ℓ p.1 p.2 := by
    rw [div_lt_div_iff₀ (by positivity) pp,one_mul,mul_comm] at low
    exact_mod_cast low
  have h₂ : ℓ p.1 p.2 < 2^d * p.1 := by
    exact_mod_cast (div_lt_iff₀ pp).mp up
  have pl : 0 < ℓ p.1 p.2 := Nat.pos_of_ne_zero (by intro e; simp [e] at h₁)
  exact mem_image.mpr ⟨_,mem_Icc.mpr
    ⟨Nat.sub_le_iff_le_add.mpr (log_scale pl h₁.le),log_scale pos h₂.le⟩,rfl⟩

lemma power_vanish (x : ℝ) (hx : x < 1) :
    Tendsto (fun k : ℕ => (k:ℝ)^x / (k:ℝ)) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (sub_pos.mpr hx)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply,neg_sub]
  rw [Real.rpow_sub (by positivity),Real.rpow_one]

/-- `lem:bins` The candidate bin counts grow uniformly while bin-boundary errors vanish. -/
theorem grid_rates (d : ℕ) (m : ℝ) :
    (∀ k, (gridSet d k).card ≤ 2*d+1) ∧
    Tendsto (fun k => gridPower (Nat.log 2 k - d)) atTop atTop ∧
    (∀ᶠ k in atTop, ∀ b ∈ gridSet d k,
      gridPower (Nat.log 2 k - d) ≤ b ∧ (b:ℝ) ≤ gridUpper d k) ∧
    Tendsto (fun k : ℕ => driftRadius k / k) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => gridUpper d k * (2*driftRadius k + m + 1) / k) atTop (𝓝 0) := by
  refine ⟨?_,?_,?_,power_vanish _ (by norm_num),?_⟩
  · intro k
    apply card_image_le.trans
    rw [Nat.card_Icc]
    omega
  · apply (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (2^(100*a+d))] with k hk
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
    change a ≤ 49 * (Nat.log 2 k - d) / 100
    omega
  · filter_upwards [eventually_gt_atTop 0] with k hk
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    constructor
    · exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_left 49 h₁))
    have exp : (↑(49*j/100:ℕ) : ℝ) ≤ (j:ℝ)*(49/100) := by
      have a : (↑(49*j/100:ℕ) : ℝ)*100 ≤ 49*j := by exact_mod_cast Nat.div_mul_le_self (49*j) 100
      linarith
    have base : 2^j ≤ 2^d*k := by
      rw [add_comm] at h₂
      refine (Nat.pow_le_pow_right (by decide) h₂).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hk.ne')
    unfold gridPower gridUpper
    push_cast
    rw [← Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) exp).trans
    rw [Real.rpow_natCast_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast base) (by norm_num)
  · let a : ℝ := 49/100
    let c : ℝ := 101/200
    have h := (((power_vanish (a+c) (by unfold a c; norm_num)).const_mul 2).add
      ((power_vanish a (by unfold a;norm_num)).const_mul (m+1))).const_mul (((2:ℝ)^d)^a)
    simp only [mul_zero,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    unfold gridUpper driftRadius
    rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_add (by positivity)]
    unfold a c
    ring

end RelativeBlocksProof
