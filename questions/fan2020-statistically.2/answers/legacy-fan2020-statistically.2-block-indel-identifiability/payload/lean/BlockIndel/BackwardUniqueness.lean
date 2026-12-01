import BlockIndel.Evolution

namespace BlockIndel

open Set Filter
open scoped Topology

/-! A real-variable Taylor proof. No analyticity hypothesis is used. -/

theorem flat_point_backward {f : ℝ → ℝ} {A D u b : ℝ}
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0))
    (hA : 0 ≤ A) (hD : 0 < D) (hu : 0 < u) (hub : u < b)
    (hflat : f =ᶠ[𝓝 b] (fun _ => 0))
    (hbound : ∀ k : ℕ, ∀ t, 0 < t →
      |iteratedDeriv k f t| ≤ A * D ^ k * (k.factorial : ℝ))
    (hshort : D * (b - u) ≤ 1 / 2) : f u = 0 := by
  have hb : 0 < b := hu.trans hub
  have hne : b ≠ u := ne_of_gt hub
  have hsubset : uIcc b u ⊆ Ioi 0 := by
    intro z hz
    rw [uIcc_of_ge hub.le] at hz
    exact hu.trans_le hz.1
  have hpoly (n : ℕ) : taylorWithinEval f n (uIcc b u) b u = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hkzero : iteratedDeriv k f b = 0 := by
      simpa using Filter.EventuallyEq.iteratedDeriv_eq k hflat
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      ((hf k).contDiffAt (isOpen_Ioi.mem_nhds hb)) (by simp), hkzero]
    simp
  have hpow (n : ℕ) : |f u| ≤ A * (1 / 2 : ℝ) ^ (n + 1) := by
    obtain ⟨z, hz, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hne
      (by simpa using ((hf (n + 1)).mono hsubset))
    have hzpos : 0 < z := by
      rw [uIoo_of_ge hub.le] at hz
      exact hu.trans hz.1
    rw [hpoly n, sub_zero] at heq
    have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have hdiff : |u - b| = b - u := by rw [abs_of_neg (sub_neg.mpr hub)]; ring
    calc
      |f u| = |iteratedDeriv (n + 1) f z| * (b - u) ^ (n + 1) /
          ((n + 1).factorial : ℝ) := by
        rw [heq, abs_div, abs_mul, abs_pow, hdiff, abs_of_pos hfac]
      _ ≤ (A * D ^ (n + 1) * ((n + 1).factorial : ℝ)) *
          (b - u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hbound (n + 1) z hzpos)
            (pow_nonneg (sub_nonneg.mpr hub.le) _)) hfac.le
      _ = A * (D * (b - u)) ^ (n + 1) := by
        rw [mul_pow]
        field_simp [ne_of_gt hfac] <;> ring
      _ ≤ A * (1 / 2 : ℝ) ^ (n + 1) := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hD.le (sub_nonneg.mpr hub.le)) hshort _) hA
  have hlim : Tendsto (fun n : ℕ => A * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.mul (hp.comp (tendsto_add_atTop_nat 1))
  have hz : |f u| ≤ 0 := le_of_tendsto hlim (Eventually.of_forall hpow)
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

theorem backward_zero_step {f : ℝ → ℝ} {A D h a : ℝ}
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0))
    (hA : 0 ≤ A) (hD : 0 < D) (hh : 0 < h) (hsmall : D * (2 * h) ≤ 1 / 2)
    (hbound : ∀ k : ℕ, ∀ t, 0 < t →
      |iteratedDeriv k f t| ≤ A * D ^ k * (k.factorial : ℝ))
    (hzero : ∀ t, 0 < t → a ≤ t → f t = 0) :
    ∀ t, 0 < t → a - h ≤ t → f t = 0 := by
  intro u hu hau
  by_cases ha : a ≤ u
  · exact hzero u hu ha
  have hua : u < a := lt_of_not_ge ha
  have hub : u < a + h := by linarith
  have hflat : f =ᶠ[𝓝 (a + h)] (fun _ => 0) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show a < a + h by linarith)] with v hv
    exact hzero v (hu.trans (hua.trans hv)) hv.le
  apply flat_point_backward hf hA hD hu hub hflat hbound
  calc
    D * (a + h - u) ≤ D * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) hD.le
    _ ≤ 1 / 2 := hsmall

theorem backward_uniqueness {f : ℝ → ℝ} {A D T : ℝ}
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Ioi 0))
    (hcont : ContinuousWithinAt f (Ici 0) 0)
    (hA : 0 ≤ A) (hD : 0 < D)
    (hbound : ∀ k : ℕ, ∀ t, 0 < t →
      |iteratedDeriv k f t| ≤ A * D ^ k * (k.factorial : ℝ))
    (hzero : ∀ t, 0 < t → T ≤ t → f t = 0) : f 0 = 0 := by
  let h : ℝ := 1 / (4 * D)
  have hh : 0 < h := by dsimp [h]; positivity
  have hs : D * (2 * h) ≤ 1 / 2 := by
    have heq : D * (2 * h) = 1 / 2 := by
      dsimp [h]
      field_simp [ne_of_gt hD] <;> ring
    exact heq.le
  have hsteps (n : ℕ) : ∀ t, 0 < t → T - (n : ℝ) * h ≤ t → f t = 0 := by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      have hn := backward_zero_step hf hA hD hh hs hbound ih
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        sub_add_eq_sub_sub] using hn
  obtain ⟨N, hN⟩ := exists_nat_gt (T / h)
  have hNT : T < (N : ℝ) * h := (div_lt_iff₀ hh).mp hN
  have hall : ∀ t, 0 < t → f t = 0 := by
    intro t ht
    exact hsteps N t ht (by linarith)
  have hEq : f =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hall t ht
  have hlim0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' hEq.symm
  exact tendsto_nhds_unique (hcont.mono Ioi_subset_Ici_self) hlim0

end BlockIndel
