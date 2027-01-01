module

public import HammingPartitions.Product

/-! Exponential decay of the finite error bound and the logarithmic
change of sample size when copies of a tree are joined. -/

@[expose] public noncomputable section

namespace HammingPartitions

open Filter Topology

/-- Exponential decrease for sublinear sequence length. Paper `main`. -/
theorem error_exponential (r : ℕ) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1)
    (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hk : Tendsto (fun i => (k i : ℝ) / (m i : ℝ)) atTop (𝓝 0)) :
    (∀ᶠ i in atTop, errorBound (m i) (k i) r γ ≤ Real.exp (-(γ / 4 * m i))) ∧
      Tendsto (fun i => errorBound (m i) (k i) r γ) atTop (𝓝 0) := by
  have hl : 0 < 4 / γ := by positivity
  have hbase : 0 < 1 - γ / 2 := by linarith
  have hs := hk.mul_const (r * Real.log (4 / γ))
  rw [zero_mul] at hs
  have ht := hs.eventually_le_const (by positivity : (0 : ℝ) < γ / 4)
  have h : ∀ᶠ i in atTop, errorBound (m i) (k i) r γ ≤ Real.exp (-(γ / 4 * m i)) := by
    filter_upwards [ht, hm.eventually (eventually_gt_atTop 0)] with i hi hmi
    have hm' : (0 : ℝ) < m i := by exact_mod_cast hmi
    have hkr : (k i : ℝ) * (r * Real.log (4 / γ)) ≤ γ / 4 * m i := by
      rwa [← div_le_iff₀ hm', mul_div_right_comm]
    have hexp : errorBound (m i) (k i) r γ =
        Real.exp (((k i * r : ℕ) : ℝ) * Real.log (4 / γ) +
          m i * Real.log (1 - γ / 2)) := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log hl, Real.exp_log hbase]
      rfl
    rw [hexp, Real.exp_le_exp, Nat.cast_mul]
    have hq := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hbase) hm'.le
    linarith
  refine ⟨h, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ?_ (Eventually.of_forall fun i => ?_) h⟩
  · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop (by positivity))
  · unfold errorBound
    positivity

/-- Logarithmic cost of joining trees. Paper `ext:confidence`. -/
theorem scaffold_length (M : ℕ) (hM : 3 ≤ M) (c c' : ℝ) (hc : 0 < c) (h : c < c') :
    ∀ᶠ n : ℕ in atTop,
      ⌈c * Real.log (M * ((n - 1 : ℕ) : ℝ))⌉₊ ≤ ⌈c' * Real.log n⌉₊ := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := (hl.const_mul_atTop (sub_pos.mpr h)).eventually
    (eventually_ge_atTop (c * Real.log M))
  filter_upwards [hb, eventually_gt_atTop 1] with n hn hne
  apply Nat.ceil_le_ceil
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hp : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hlog := Real.log_le_log hp (show ((n - 1 : ℕ) : ℝ) ≤ n by
    exact_mod_cast Nat.sub_le n 1)
  rw [Real.log_mul hm.ne' hp.ne']
  nlinarith

/-- Any family admitting the scaffold simulation and deletion of excess
observations has the same logarithmic threshold at every fixed confidence. Paper `ext:confidence`. -/
theorem confidence_amplification
    {Θ A : ℕ → Type} {X : ℕ → ℕ → Type} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    [∀ n k, Fintype (X n k)]
    (G : ∀ n k, Θ n → X n k → A n → ℝ) (hG : ∀ n k θ x a, 0 ≤ G n k θ x a)
    (attach : ∀ n M k k' b, 4 ≤ n → 3 ≤ M → k ≤ k' →
      guarantee (G (M * (n - 1)) k) b → guarantee (parallelGame M (G n k')) b)
    (c c' b : ℝ) (hc : 0 < c) (h : c < c') (hb : 0 < b)
    (hbig : ∀ᶠ n in atTop, guarantee (G n ⌈c * Real.log n⌉₊) b) :
    ∀ s : ℝ, 0 ≤ s → s < 1 → ∀ᶠ n in atTop, guarantee (G n ⌈c' * Real.log n⌉₊) s := by
  intro s hs hs'
  obtain ⟨M,hM,hp⟩ := ((eventually_ge_atTop 3).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hs hs').eventually_lt_const hb)).exists
  have ht : Tendsto (fun n : ℕ => M * (n - 1)) atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := id) _ tendsto_id
    filter_upwards [eventually_ge_atTop 4] with n hn
    change n ≤ M * (n - 1)
    exact le_trans (show n ≤ 3 * (n - 1) by omega) (Nat.mul_le_mul_right _ hM)
  filter_upwards [eventually_ge_atTop 4, ht.eventually hbig,
    scaffold_length M hM c c' hc h] with n hn hl hk
  apply amplify _ (hG _ _) M s b hs hp
  apply attach _ _ _ _ _ hn hM _ hl
  simpa only [Nat.cast_mul] using hk

end HammingPartitions
