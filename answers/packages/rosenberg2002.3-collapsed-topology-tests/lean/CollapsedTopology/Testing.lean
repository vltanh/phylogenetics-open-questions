import CollapsedTopology.Likelihood

open Filter Topology

namespace CollapsedTopology

theorem conditional_parameter_bounds {p : Law} (hp : PositiveLaw p) :
    0 < conditionalParameter p ∧ conditionalParameter p < 1 := by
  have hs : 0 < p.ab + p.ac := add_pos hp.1 hp.2.1
  constructor
  · exact div_pos hp.1 hs
  · dsimp [conditionalParameter]
    rw [div_lt_iff₀ hs]
    linarith [hp.2.1]

theorem threshold_bc {tau d : ℝ} (ht : 0 ≤ tau) (hd : |d| ≤ tau) :
    thresholdChoice tau d = .bc := by
  obtain ⟨hl, hr⟩ := abs_le.mp hd
  simp [thresholdChoice, not_lt.mpr hr, not_lt.mpr hl]

theorem threshold_ab {tau d estimate : ℝ} (hd : 0 < d)
    (ht : tau < d / 2) (he : |estimate - d| ≤ d / 2) :
    thresholdChoice tau estimate = .ab := by
  obtain ⟨hl, hr⟩ := abs_le.mp he
  have : tau < estimate := by linarith
  simp [thresholdChoice, this]

theorem threshold_ac {tau d estimate : ℝ} (hd : d < 0) (ht0 : 0 ≤ tau)
    (ht : tau < -d / 2) (he : |estimate - d| ≤ -d / 2) :
    thresholdChoice tau estimate = .ac := by
  obtain ⟨hl, hr⟩ := abs_le.mp he
  have hleft : estimate < -tau := by linarith
  have hright : ¬ tau < estimate := by linarith
  simp [thresholdChoice, hright, hleft]

theorem conditional_parameter_sign {p : Law} (hp : PositiveLaw p) :
    (1 / 2 < conditionalParameter p ↔ 0 < contrast p) ∧
    (conditionalParameter p < 1 / 2 ↔ contrast p < 0) ∧
    (conditionalParameter p = 1 / 2 ↔ contrast p = 0) := by
  have hs : 0 < p.ab + p.ac := add_pos hp.1 hp.2.1
  dsimp [conditionalParameter, contrast]
  constructor
  · rw [lt_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  constructor
  · rw [div_lt_iff₀ hs]
    constructor <;> intro h <;> linarith
  · rw [div_eq_iff (ne_of_gt hs)]
    constructor <;> intro h <;> linarith

theorem conditional_factorization (i j k : ℕ) {p : Law} (hp : PositiveLaw p) :
    likelihood i j k p = (p.ab + p.ac) ^ (i + j) * p.bc ^ k *
      coinLikelihood i j (conditionalParameter p) := by
  have hs : p.ab + p.ac ≠ 0 := ne_of_gt (add_pos hp.1 hp.2.1)
  have he : 1 - p.ab / (p.ab + p.ac) = p.ac / (p.ab + p.ac) := by
    field_simp [hs]
    <;> ring
  dsimp [likelihood, coinLikelihood, conditionalParameter]
  rw [he, pow_add, div_pow, div_pow]
  field_simp [hs]
  <;> ring

theorem rejection_continuous_ab (L : ℕ) (phi : (Fin L → Fin 3) → ℝ) (x : ℝ) :
    Continuous (fun y : ℝ => rejectionProbability L phi (sister x y)) := by
  unfold rejectionProbability
  apply continuous_finsetSum
  intro sample hsample
  apply continuous_const.mul
  change Continuous (fun y : ℝ => ∏ i : Fin L, categoryWeight (sister x y) (sample i))
  apply continuous_finsetProd Finset.univ
  intro i hi
  unfold categoryWeight
  split_ifs <;> dsimp [sister] <;> fun_prop

theorem rejection_continuous_ac (L : ℕ) (phi : (Fin L → Fin 3) → ℝ) (x : ℝ) :
    Continuous (fun y : ℝ => rejectionProbability L phi (exchangeBC (sister x y))) := by
  unfold rejectionProbability
  apply continuous_finsetSum
  intro sample hsample
  apply continuous_const.mul
  change Continuous (fun y : ℝ => ∏ i : Fin L, categoryWeight (exchangeBC (sister x y)) (sample i))
  apply continuous_finsetProd Finset.univ
  intro i hi
  unfold categoryWeight
  split_ifs <;> dsimp [exchangeBC, sister] <;> fun_prop

theorem uniform_testing_obstruction_ab (L : ℕ) (phi : (Fin L → Fin 3) → ℝ)
    {x y alpha : ℝ} (h : Interior x y) (hw : 6 < outgroupCoord x y)
    (hlevel : ∀ a b : ℝ, Interior a b → rejectionProbability L phi (sister a b) ≤ alpha) :
    rejectionProbability L phi (outgroupA x y) ≤ alpha := by
  have hs0 : 0 < outgroupCoord x y - 6 := by linarith
  have hs1 : outgroupCoord x y - 6 < 1 := by linarith [(outgroup_range h).2]
  have hc := rejection_continuous_ab L phi (outgroupCoord x y - 6)
  have ht : Tendsto (fun b : ℝ => rejectionProbability L phi
      (sister (outgroupCoord x y - 6) b)) (𝓝[<] (1 : ℝ))
      (𝓝 (rejectionProbability L phi (sister (outgroupCoord x y - 6) 1))) :=
    hc.continuousAt.tendsto.mono_left inf_le_left
  have hl : rejectionProbability L phi (sister (outgroupCoord x y - 6) 1) ≤ alpha := by
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with b hb
    exact hlevel _ _ ⟨hs0, hs1, hb.1, hb.2⟩
  rwa [(boundary_alias x y).1] at hl

theorem uniform_testing_obstruction_ac (L : ℕ) (phi : (Fin L → Fin 3) → ℝ)
    {x y alpha : ℝ} (h : Interior x y) (hw : 6 < outgroupCoord x y)
    (hlevel : ∀ a b : ℝ, Interior a b →
      rejectionProbability L phi (exchangeBC (sister a b)) ≤ alpha) :
    rejectionProbability L phi (outgroupA x y) ≤ alpha := by
  have hs0 : 0 < outgroupCoord x y - 6 := by linarith
  have hs1 : outgroupCoord x y - 6 < 1 := by linarith [(outgroup_range h).2]
  have hc := rejection_continuous_ac L phi (outgroupCoord x y - 6)
  have ht : Tendsto (fun b : ℝ => rejectionProbability L phi
      (exchangeBC (sister (outgroupCoord x y - 6) b))) (𝓝[<] (1 : ℝ))
      (𝓝 (rejectionProbability L phi (exchangeBC (sister (outgroupCoord x y - 6) 1)))) :=
    hc.continuousAt.tendsto.mono_left inf_le_left
  have hl : rejectionProbability L phi (exchangeBC (sister (outgroupCoord x y - 6) 1))
      ≤ alpha := by
    apply le_of_tendsto ht
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with b hb
    exact hlevel _ _ ⟨hs0, hs1, hb.1, hb.2⟩
  rwa [(boundary_alias x y).2] at hl

end CollapsedTopology
