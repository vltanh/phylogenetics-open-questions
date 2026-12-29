module

public import BipartitionCover.Blockers

@[expose] public section

namespace BipartitionCover

open Filter Topology Set

theorem finite_stem_limit (k M : ℕ) {f δ : ℝ}
    (hall : ∀ h : ℝ, f ≤ h → 1 - (1 - (tripleBlocker f h)^k)^M ≤ δ) :
    1 - (1 - ((2/3:ℝ) * Real.exp (-f))^k)^M ≤ δ := by
  have hm : Tendsto (fun h : ℝ => -3*h) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have he : Tendsto (fun h : ℝ => Real.exp (-3*h)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hm
  have ht : Tendsto (fun h : ℝ => tripleBlocker f h) atTop
      (𝓝 ((2/3:ℝ) * Real.exp (-f))) := by
    simpa [tripleBlocker] using ((tendsto_const_nhds (x := (2/3:ℝ) * Real.exp (-f))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub he))
  apply le_of_tendsto ((tendsto_const_nhds (x := (1:ℝ))).sub
    (((tendsto_const_nhds (x := (1:ℝ))).sub (ht.pow k)).pow M))
  exact (eventually_ge_atTop f).mono hall

theorem uniform_stem_obstruction (k M : ℕ) {f δ : ℝ}
    (hM : 0 < M) (hf : 0 < f) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hall : ∀ h : ℝ, f ≤ h → 1 - (1 - (tripleBlocker f h)^k)^M ≤ δ) :
    Real.log ((M:ℝ)/(-Real.log (1-δ))) ≤ (k:ℝ)*(f+Real.log (3/2)) := by
  have hp := Real.exp_pos (-f)
  have hu := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hf)
  have eq : Real.exp (-(f + Real.log (3/2))) = (2/3:ℝ) * Real.exp (-f) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by norm_num : (0:ℝ)<3/2)]
    ring
  exact blocker_exponential_scale k M hM (by positivity) (by linarith) hδ0 hδ1 eq.le
    (finite_stem_limit k M hall)

theorem absorption_eigenfunction (j : ℕ) :
    (j:ℝ) * (j+1) / 2 *
      (3 * (↑(j-1) : ℝ) / (↑(j-1) + 2) - 3 * (j:ℝ) / (j+2)) =
      -(3 * (j:ℝ) / (j+2)) := by
  cases j with
  | zero => norm_num
  | succ j =>
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

theorem finite_absorption_tail (m : ℕ) {f : ℝ} (hf : 0 < f)
    (p : ℝ → ℕ → ℝ)
    (hn : ∀ j ∈ Finset.range m, 0 ≤ p f j)
    (ht : ∑ j ∈ Finset.range m, p 0 j = 1)
    (hp : ∀ j ∈ Finset.range m, 0 ≤ p 0 j)
    (hc : ∀ g : ℕ → ℝ, ContinuousOn
      (fun t => ∑ j ∈ Finset.range m, p t j * g j) (Icc 0 f))
    (hgen : ∀ (g : ℕ → ℝ) (t : ℝ), t ∈ Ioo 0 f →
      HasDerivAt (fun u => ∑ j ∈ Finset.range m, p u j * g j)
        (∑ j ∈ Finset.range m, p t j * ((j:ℝ) * (j+1) / 2 * (g (j-1) - g j))) t) :
    (∑ j ∈ Finset.range m, if j = 0 then 0 else p f j) ≤ 3 * Real.exp (-f) := by
  let g : ℕ → ℝ := fun j => 3 * (j:ℝ) / (j+2)
  let G := fun t : ℝ => ∑ j ∈ Finset.range m, p t j * g j
  have dG : ∀ t ∈ Ioo 0 f, HasDerivAt G (-G t) t := by
    intro t h
    simpa only [g, absorption_eigenfunction, mul_neg, Finset.sum_neg_distrib] using hgen g t h
  have hd : ∀ t ∈ Ioo 0 f,
      HasDerivAt (fun u => Real.exp u * G u) 0 t := by
    intro t h
    simpa only [mul_neg, add_neg_cancel] using (Real.hasDerivAt_exp t).fun_mul (dG t h)
  obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope (fun u => Real.exp u * G u) (fun _ => 0)
    hf (Real.continuous_exp.continuousOn.mul (hc g)) hd
  have heq : Real.exp f * G f = G 0 := by
    simp only [Real.exp_zero, one_mul, sub_zero] at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hf.ne')
  have h0 : G 0 ≤ 3 := by
    calc
      G 0 ≤ ∑ j ∈ Finset.range m, p 0 j * 3 := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hp j hj)
        exact (div_le_iff₀ (by positivity : (0:ℝ) < j + 2)).mpr (by linarith)
      _ = 3 := by rw [← Finset.sum_mul, ht, one_mul]
  calc
    _ ≤ G f := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases hz : j = 0
      · simp [hz, g]
      simp only [hz, ↓reduceIte]
      have hj1 : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      have hg : 1 ≤ g j :=
        (le_div_iff₀ (by positivity : (0:ℝ) < j + 2)).mpr (by linarith)
      exact le_mul_of_one_le_right (hn j hj) hg
    _ ≤ 3 * Real.exp (-f) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos f), mul_comm, heq]
      exact h0

theorem long_branch_cap (k : ℕ) {s f δ F : ℝ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hbound : F ≤ s * (3 * Real.exp (-f))^k)
    (hk : Real.log (s/δ) ≤ (k:ℝ) * (f - Real.log 3)) : F ≤ δ := by
  have he := Real.exp_le_exp.mpr hk
  rw [Real.exp_log (div_pos hs hδ), Real.exp_natCast_mul] at he
  have hi : 3 * Real.exp (-f) = (Real.exp (f - Real.log 3))⁻¹ := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 3), inv_div, Real.exp_neg,
      div_eq_mul_inv]
  apply hbound.trans
  rw [hi, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (Real.exp_pos _) _), mul_comm]
  exact (div_le_iff₀ hδ).mp he

theorem exact_stem_obstruction (k M : ℕ) {f δ : ℝ}
    (hM : 0 < M) (hf : 0 < f) (hδ1 : δ < 1)
    (hall : ∀ h : ℝ, f ≤ h → 1 - (1 - (tripleBlocker f h)^k)^M ≤ δ) :
    ((2/3:ℝ)*Real.exp (-f))^k ≤ 1 - (1-δ)^((M:ℝ)⁻¹) := by
  have hh := finite_stem_limit k M hall
  have hq : ((2/3:ℝ)*Real.exp (-f))^k ≤ 1 :=
    pow_le_one₀ (by positivity) (by linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hf)])
  have h0 : 0 ≤ 1 - ((2/3:ℝ)*Real.exp (-f))^k := sub_nonneg.mpr hq
  have h : (1-δ)^((M:ℝ)⁻¹) ≤ 1 - ((2/3:ℝ)*Real.exp (-f))^k := by
    apply le_of_pow_le_pow_left₀ hM.ne' h0
    rw [Real.rpow_inv_natCast_pow (by linarith) hM.ne']
    linarith
  linarith

end BipartitionCover
