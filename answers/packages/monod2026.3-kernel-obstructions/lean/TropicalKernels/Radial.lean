import TropicalKernels.Geometry

namespace TropicalKernels
open scoped BigOperators Topology
open Filter
noncomputable section

theorem bipartite_metric (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    MetricArray (bipartiteDist m r) := by
  classical
  constructor
  · intro i j
    unfold bipartiteDist
    split_ifs <;> linarith
  · intro i
    simp [bipartiteDist]
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    by_cases hrow : i.1 = j.1
    · simp [bipartiteDist, hij, Ne.symm hij, hrow]
    · simp [bipartiteDist, hij, Ne.symm hij, hrow, Ne.symm hrow]
  · intro i j k
    by_cases hik : i = k
    · subst k
      have hi : 0 ≤ bipartiteDist m r i j := by
        unfold bipartiteDist; split_ifs <;> linarith
      have hj : 0 ≤ bipartiteDist m r j i := by
        unfold bipartiteDist; split_ifs <;> linarith
      simpa [bipartiteDist] using add_nonneg hi hj
    by_cases hij : i = j
    · subst j; simp [bipartiteDist]
    by_cases hjk : j = k
    · subst k; simp [bipartiteDist]
    unfold bipartiteDist
    simp only [hij, hjk, hik, if_false]
    split_ifs <;> linarith

theorem bipartite_weight_zero (m : ℕ) :
    (∑ i : Fin 2 × Fin m, bipartiteWeight m i) = 0 := by
  simp [bipartiteWeight, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem diagonal_row_sum (m : ℕ) (a b : ℝ) (i : Fin m) :
    (∑ j : Fin m, if i = j then a else b) = a + ((m : ℝ) - 1) * b := by
  classical
  have heq : ∀ j : Fin m, (if i = j then a else b) =
      b + if i = j then a - b else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [heq]
  simp [Finset.sum_add_distrib]
  ring

theorem bipartite_radial_quadratic (m : ℕ) (r : ℝ) (ψ : ℝ → ℝ) :
    qform (fun i j => ψ (bipartiteDist m r i j)) (bipartiteWeight m) =
      2 * (m : ℝ) * (ψ 0 + ((m : ℝ) - 1) * ψ (2 * r) - (m : ℝ) * ψ r) := by
  classical
  have hrow (i : Fin m) :
      (∑ j : Fin m, ψ (if i = j then 0 else 2 * r)) =
        ψ 0 + ((m : ℝ) - 1) * ψ (2 * r) := by
    simp_rw [apply_ite ψ]
    exact diagonal_row_sum m (ψ 0) (ψ (2 * r)) i
  simp only [qform, Fintype.sum_prod_type, Fin.sum_univ_two,
    bipartiteDist, bipartiteWeight, Prod.mk.injEq]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow]
  ring

theorem radial_drop_witness (a b c : ℝ) (hbc : c < b) :
    ∃ m : ℕ, 0 < m ∧
      2 * (m : ℝ) * (a + ((m : ℝ) - 1) * c - (m : ℝ) * b) < 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((a - c) / (b - c)))
  have hm1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hm0 : 0 < m := by exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) hm1)
  have hdiv : (a - c) / (b - c) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hlin : a - c < (m : ℝ) * (b - c) :=
    (div_lt_iff₀ (sub_pos.mpr hbc)).mp hdiv
  refine ⟨m, hm0, ?_⟩
  apply mul_neg_of_pos_of_neg (by positivity)
  nlinarith

theorem radial_drop_threshold (m : ℕ) (hm : 0 < m) (a b c : ℝ)
    (hbc : c < b) (hbound : (a - c) / (b - c) < m) :
    2 * (m : ℝ) * (a + ((m : ℝ) - 1) * c - (m : ℝ) * b) < 0 := by
  have hlin : a - c < (m : ℝ) * (b - c) :=
    (div_lt_iff₀ (sub_pos.mpr hbc)).mp hbound
  apply mul_neg_of_pos_of_neg (by positivity)
  nlinarith

theorem metric_universal_nonnegative (ψ : ℝ → ℝ) (hψ : MetricUniversalPSD ψ) :
    0 ≤ ψ 0 := by
  have hd : MetricArray (fun (_ _ : Unit) => (0 : ℝ)) := by
    constructor <;> intros <;> norm_num
  have hp := hψ Unit (fun _ _ => 0) hd (fun _ => 1)
  simpa [qform] using hp

theorem metric_universal_bound (ψ : ℝ → ℝ) (hψ : MetricUniversalPSD ψ)
    (r : ℝ) (hr : 0 ≤ r) : ψ r ≤ ψ 0 := by
  have hp := hψ (Fin 2 × Fin 1) (bipartiteDist 1 r) (bipartite_metric 1 r hr)
    (bipartiteWeight 1)
  rw [bipartite_radial_quadratic] at hp
  norm_num at hp
  linarith

theorem metric_universal_doubling (ψ : ℝ → ℝ) (hψ : MetricUniversalPSD ψ)
    (r : ℝ) (hr : 0 ≤ r) : ψ r ≤ ψ (2 * r) := by
  by_contra h
  have hdrop : ψ (2 * r) < ψ r := lt_of_not_ge h
  obtain ⟨m, hm, hneg⟩ := radial_drop_witness (ψ 0) (ψ r) (ψ (2 * r)) hdrop
  have hp := hψ (Fin 2 × Fin m) (bipartiteDist m r) (bipartite_metric m r hr)
    (bipartiteWeight m)
  rw [bipartite_radial_quadratic] at hp
  linarith

theorem dyadic_constancy (ψ : ℝ → ℝ) (hcont : ContinuousAt ψ 0)
    (hbound : ∀ r, 0 ≤ r → ψ r ≤ ψ 0)
    (hdouble : ∀ r, 0 ≤ r → ψ r ≤ ψ (2 * r)) :
    ∀ r, 0 ≤ r → ψ r = ψ 0 := by
  intro r hr
  have hseq : ∀ k : ℕ, ψ (r * (1 / 2 : ℝ) ^ k) ≤ ψ r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 0 ≤ r * (1 / 2 : ℝ) ^ (k + 1) := by positivity
      have hs := hdouble _ hpos
      have heq : 2 * (r * (1 / 2 : ℝ) ^ (k + 1)) = r * (1 / 2 : ℝ) ^ k := by
        rw [pow_succ]; ring
      rw [heq] at hs
      exact hs.trans ih
  have ht : Tendsto (fun k : ℕ => r * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul r
  have hlim : ψ 0 ≤ ψ r := le_of_tendsto (hcont.tendsto.comp ht)
    (Filter.Eventually.of_forall hseq)
  exact le_antisymm (hbound r hr) hlim

theorem universal_radial_constant (ψ : ℝ → ℝ) (hcont : ContinuousAt ψ 0)
    (hψ : CaterpillarUniversalPSD ψ) :
    0 ≤ ψ 0 ∧ ∀ r, 0 ≤ r → ψ r = ψ 0 := by
  have hm := caterpillar_universal_implies_metric ψ hψ
  exact ⟨metric_universal_nonnegative ψ hm,
    dyadic_constancy ψ hcont (metric_universal_bound ψ hm) (metric_universal_doubling ψ hm)⟩

theorem constant_qform {α : Type*} [Fintype α] (a : ℝ) (c : α → ℝ) :
    qform (fun _ _ : α => a) c = a * (∑ i, c i) ^ 2 := by
  simp only [qform, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem constant_radial_sufficient (ψ : ℝ → ℝ) (h0 : 0 ≤ ψ 0)
    (hc : ∀ r, 0 ≤ r → ψ r = ψ 0) : CaterpillarUniversalPSD ψ := by
  intro α _ _ q h _ c
  have heq : (fun i j => ψ (tropicalDist (caterpillar (h i)) (caterpillar (h j)))) =
      (fun (_ _ : α) => ψ 0) := by
    funext i j
    exact hc _ ((tropicalDist_le_iff _ _ _).mp le_rfl).1
  rw [heq, constant_qform]
  exact mul_nonneg h0 (sq_nonneg _)

theorem no_universal_exponential (p lam : ℝ) (hp : 0 < p) (hlam : 0 < lam) :
    ¬ CaterpillarUniversalPSD (fun r => Real.exp (-lam * r ^ p)) := by
  intro h
  have hm := caterpillar_universal_implies_metric _ h
  have hd := metric_universal_doubling _ hm 1 (by norm_num)
  norm_num only [mul_one, Real.one_rpow] at hd
  have hpow : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have he : Real.exp (-lam * (2 : ℝ) ^ p) < Real.exp (-lam) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

theorem all_power_negative_type_failure (p : ℝ) (hp : 0 < p) :
    ∃ m : ℕ, 0 < m ∧
      0 < qform (fun i j => (bipartiteDist m 1 i j) ^ p) (bipartiteWeight m) := by
  have hpow : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  obtain ⟨m, hm, hneg⟩ := radial_drop_witness 0 (-1) (-((2 : ℝ) ^ p)) (by linarith)
  refine ⟨m, hm, ?_⟩
  rw [bipartite_radial_quadratic m 1 (fun x => x ^ p)]
  simp only [mul_one, Real.zero_rpow (ne_of_gt hp), Real.one_rpow]
  nlinarith

theorem power_negative_type_threshold (p : ℝ) (hp : 0 < p) (m : ℕ)
    (hm : (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) < m) :
    0 < qform (fun i j => (bipartiteDist m 1 i j) ^ p) (bipartiteWeight m) := by
  have hpow : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hd : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr hpow
  have hm0 : (0 : ℝ) < m :=
    lt_trans (div_pos (lt_trans (by norm_num : (0 : ℝ) < 1) hpow) hd) hm
  have hlin : (2 : ℝ) ^ p < (m : ℝ) * ((2 : ℝ) ^ p - 1) :=
    (div_lt_iff₀ hd).mp hm
  rw [bipartite_radial_quadratic m 1 (fun x => x ^ p)]
  simp only [mul_one, Real.zero_rpow (ne_of_gt hp), Real.one_rpow]
  apply mul_pos (by positivity)
  nlinarith

end
end TropicalKernels
