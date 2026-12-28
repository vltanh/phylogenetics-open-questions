import SubdivisionClosure.Grids

namespace SubdivisionClosure

open Filter Set
open scoped Topology

theorem tendsto_of_error {u : ℕ → ℝ} {x : ℝ}
    (h : ∀ n, |u n - x| < 1 / ((n : ℝ) + 1)) : Tendsto u atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.2
  simp only [Real.dist_eq]
  exact squeeze_zero (fun n => abs_nonneg _) (fun n => (h n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Below unit modulus, a nonzero limit of variable powers has a bounded exponent. -/
theorem nonzero_power_limit {u : ℕ → ℝ} {m : ℕ → ℕ} {lam t : ℝ}
    (hu : Tendsto u atTop (𝓝 lam))
    (hv : Tendsto (fun n => u n ^ m n) atTop (𝓝 t))
    (hm : ∀ n, 1 ≤ m n) (hlam : |lam| < 1) (ht : t ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ t = lam ^ k := by
  let c := (|lam| + 1) / 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hlamc : |lam| < c := by dsimp [c]; linarith
  have ht0 : 0 < |t| := abs_pos.mpr ht
  have hevent : ∀ᶠ n in atTop, |u n| < c := hu.abs.eventually (gt_mem_nhds hlamc)
  have hlarge : ∀ᶠ n in atTop, |t| / 2 < |u n ^ m n| :=
    hv.abs.eventually (lt_mem_nhds (by linarith : |t| / 2 < |t|))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < |t| / 2) hc1
  have hbounded : ∀ᶠ n in atTop, m n < N := by
    filter_upwards [hevent, hlarge] with n hun hvn
    by_contra hnot
    have hNm : N ≤ m n := by omega
    have hpow : |u n ^ m n| ≤ c ^ N := by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) hun.le _).trans
        (pow_le_pow_of_le_one hc0 hc1.le hNm)
    linarith
  have hfreq : ∃ᶠ n in atTop, ∃ k ∈ Finset.range N, m n = k := by
    apply hbounded.frequently.mono
    intro n hn
    exact ⟨m n, Finset.mem_range.2 hn, rfl⟩
  obtain ⟨k, hk, hf⟩ := (Finset.frequently_exists (Finset.range N)).1 hfreq
  obtain ⟨φ, hφ, heq⟩ := extraction_of_frequently_atTop hf
  have hk1 : 1 ≤ k := by simpa [heq 0] using hm (φ 0)
  have hfixed := (hu.comp hφ.tendsto_atTop).pow k
  have hactual := hv.comp hφ.tendsto_atTop
  have hfun : (fun n => u (φ n) ^ m (φ n)) = fun n => u (φ n) ^ k := by
    funext n
    rw [heq n]
  change Tendsto (fun n => u (φ n) ^ m (φ n)) atTop (𝓝 t) at hactual
  rw [hfun] at hactual
  exact ⟨k, hk1, tendsto_nhds_unique hactual hfixed⟩

theorem negative_power_limit {u : ℕ → ℝ} {m : ℕ → ℕ} {lam t : ℝ}
    (hu : Tendsto u atTop (𝓝 lam))
    (hv : Tendsto (fun n => u n ^ m n) atTop (𝓝 t))
    (hm : ∀ n, 1 ≤ m n) (ht : t < 0) : lam < 0 := by
  by_contra hnot
  have hlam0 : 0 ≤ lam := le_of_not_gt hnot
  by_cases hz : lam = 0
  · obtain ⟨k, hk, heq⟩ := nonzero_power_limit hu hv hm (by simp [hz]) (ne_of_lt ht)
    rw [hz, zero_pow (by omega : k ≠ 0)] at heq
    linarith
  · have hlampos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hz)
    have hpos : ∀ᶠ n in atTop, 0 < u n := hu.eventually (lt_mem_nhds hlampos)
    have hnon : ∀ᶠ n in atTop, 0 ≤ u n ^ m n :=
      hpos.mono (fun n hn => pow_nonneg hn.le _)
    have hlim : 0 ≤ t := ge_of_tendsto hv hnon
    linarith

theorem admissible_limit {p t : ℕ → ℝ} {p₀ t₀ : ℝ}
    (hp : Tendsto p atTop (𝓝 p₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (h : ∀ n, Admissible (p n) (t n)) : Admissible p₀ t₀ := by
  refine ⟨ge_of_tendsto hp (Eventually.of_forall (fun n => (h n).1)),
    le_of_tendsto hp (Eventually.of_forall (fun n => (h n).2.1)),
    ge_of_tendsto ht (Eventually.of_forall (fun n => (h n).2.2.1)),
    le_of_tendsto ht (Eventually.of_forall (fun n => (h n).2.2.2.1)), ?_, ?_⟩
  · exact le_of_tendsto (hp.mul (tendsto_const_nhds.sub ht))
      (Eventually.of_forall (fun n => (h n).2.2.2.2.1))
  · exact le_of_tendsto ((tendsto_const_nhds.sub hp).mul (tendsto_const_nhds.sub ht))
      (Eventually.of_forall (fun n => (h n).2.2.2.2.2))

end SubdivisionClosure
