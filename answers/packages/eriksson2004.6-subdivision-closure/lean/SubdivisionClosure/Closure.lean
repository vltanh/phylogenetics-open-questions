import SubdivisionClosure.Limits

namespace SubdivisionClosure

open Filter Set
open scoped Topology

/-- All possible simultaneous limits, including the negative and symmetric boundary cases. -/
theorem approximable_classified {E : Type*} {M : E → Kernel}
    (hM : ∀ e, (M e).Stochastic) (h : Approximable M) : Classified M := by
  classical
  have hseq : ∀ n : ℕ, ∃ A : Kernel, A.Stochastic ∧
      ∃ m : E → ℕ, (∀ e, 1 ≤ m e) ∧
        ∀ e, Kernel.Close (1 / ((n : ℝ) + 1)) (A.power (m e)) (M e) := by
    intro n
    exact h _ (by positivity)
  choose A hA m hm hclose using hseq
  choose p lam hadm hrep using fun n => stochastic_spectral (A n) (hA n)
  have compact : IsCompact ((Icc (0 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨z, hz, φ, hφ, hlim⟩ := compact.tendsto_subseq
    (x := fun n => (p n, lam n))
    (fun n => ⟨⟨(hadm n).1, (hadm n).2.1⟩,
      ⟨(hadm n).2.2.1, (hadm n).2.2.2.1⟩⟩)
  have hp : Tendsto (fun n => p (φ n)) atTop (𝓝 z.1) := hlim.fst_nhds
  have hlam : Tendsto (fun n => lam (φ n)) atTop (𝓝 z.2) := hlim.snd_nhds
  have hparam : Admissible z.1 z.2 :=
    admissible_limit hp hlam (fun n => hadm (φ n))
  have ha : ∀ e, Tendsto (fun n => ((A n).power (m n e)).a) atTop (𝓝 (M e).a) := by
    intro e
    exact tendsto_of_error (fun n => (hclose n e).1)
  have hb : ∀ e, Tendsto (fun n => ((A n).power (m n e)).b) atTop (𝓝 (M e).b) := by
    intro e
    exact tendsto_of_error (fun n => (hclose n e).2)
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hdet : ∀ e, Tendsto (fun n => lam n ^ m n e) atTop (𝓝 (M e).det) := by
    intro e
    have hbase := (hone.sub (ha e)).sub (hb e)
    change Tendsto (fun n => ((A n).power (m n e)).det) atTop (𝓝 (M e).det) at hbase
    simpa only [hrep, spectral_power, spectral_det] using hbase
  have hdetSub : ∀ e, Tendsto (fun n => lam (φ n) ^ m (φ n) e) atTop (𝓝 (M e).det) :=
    fun e => (hdet e).comp hφ.tendsto_atTop
  have hform : ∀ e, M e = spectral z.1 (M e).det := by
    intro e
    have ha' := (ha e).comp hφ.tendsto_atTop
    have hb' := (hb e).comp hφ.tendsto_atTop
    change Tendsto (fun n => ((A (φ n)).power (m (φ n) e)).a) atTop (𝓝 (M e).a) at ha'
    change Tendsto (fun n => ((A (φ n)).power (m (φ n) e)).b) atTop (𝓝 (M e).b) at hb'
    simp only [hrep, spectral_power] at ha' hb'
    simp only [spectral] at ha' hb'
    apply Kernel.ext
    · exact tendsto_nhds_unique ha' (hp.mul (hone.sub (hdetSub e)))
    · exact tendsto_nhds_unique hb'
        ((hone.sub hp).mul (hone.sub (hdetSub e)))
  refine ⟨z.1, hz.1.1, hz.1.2, fun e => (M e).det, hform, ?_⟩
  by_cases hnon : ∀ e, 0 ≤ (M e).det
  · exact Or.inl (fun e => ⟨hnon e, (stochastic_det_bounds (hM e)).2⟩)
  · push_neg at hnon
    obtain ⟨e₀, he₀⟩ := hnon
    have hlamneg : z.2 < 0 :=
      negative_power_limit hlam (hdetSub e₀) (fun n => hm (φ n) e₀) he₀
    by_cases hminus : z.2 = -1
    · right
      left
      refine ⟨admissible_neg_one (by simpa [hminus] using hparam), ?_⟩
      exact fun e => stochastic_det_bounds (hM e)
    · have hlamlower : -1 < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm hminus)
      right
      right
      refine ⟨z.2, hparam, hlamlower, hlamneg, ?_⟩
      intro e
      by_cases he : (M e).det = 0
      · exact Or.inl he
      · right
        exact nonzero_power_limit hlam (hdetSub e) (fun n => hm (φ n) e)
          (abs_lt.2 ⟨hlamlower, by linarith⟩) he

/-- Exact stochastic answer to the positive-integer edge-subdivision approximation problem. -/
theorem subdivision_approx_iff {E : Type*} (M : E → Kernel)
    (hM : ∀ e, (M e).Stochastic) : Approximable M ↔ Classified M :=
  ⟨approximable_classified hM, classified_approximable⟩

/-- In the nonnegative determinant sector, a common stationary parameter is the only obstruction. -/
theorem nonnegative_approx_iff {E : Type*} (M : E → Kernel)
    (hM : ∀ e, (M e).Stochastic) (hdet : ∀ e, 0 ≤ (M e).det) :
    Approximable M ↔ ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ e, M e = spectral p (M e).det := by
  constructor
  · intro h
    obtain ⟨p, hp0, hp1, t, hform, hcases⟩ := approximable_classified hM h
    refine ⟨p, hp0, hp1, ?_⟩
    intro e
    have ht : (M e).det = t e := by rw [hform e, spectral_det]
    simpa [ht] using hform e
  · rintro ⟨p, hp0, hp1, hform⟩
    apply classified_approximable
    refine ⟨p, hp0, hp1, fun e => (M e).det, hform, Or.inl ?_⟩
    exact fun e => ⟨hdet e, (stochastic_det_bounds (hM e)).2⟩

/-- A positive power of a negative base uses at least two factors. -/
theorem positive_power_bound {lam ρ t : ℝ} {m : ℕ}
    (hlam : lam < 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmag : |lam| ≤ ρ)
    (hm : 1 ≤ m) (heq : t = lam ^ m) (ht : 0 < t) : t ≤ ρ ^ 2 := by
  have hm2 : 2 ≤ m := by
    by_contra h
    have hm1 : m = 1 := by omega
    simp only [hm1, pow_one] at heq
    linarith
  calc
    t = |lam ^ m| := by rw [← heq, abs_of_pos ht]
    _ = |lam| ^ m := abs_pow _ _
    _ ≤ ρ ^ m := pow_le_pow_left₀ (abs_nonneg _) hmag _
    _ ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 hm2

theorem obstruction_stochastic (e : Bool) : (obstruction e).Stochastic := by
  cases e <;> norm_num [obstruction, spectral, Kernel.Stochastic]

theorem obstruction_positive (e i j : Bool) : 0 < (obstruction e).entry i j := by
  cases e <;> cases i <;> cases j <;> norm_num [obstruction, spectral, Kernel.entry]

theorem obstruction_commutes :
    (obstruction false).mul (obstruction true) =
      (obstruction true).mul (obstruction false) := by
  simp only [obstruction, spectral_mul]
  congr 1 <;> ring

/-- Strictly positive, commuting kernels need not be limits of common stochastic powers. -/
theorem obstruction_not_approximable : ¬Approximable obstruction := by
  intro h
  obtain ⟨p, hp0, hp1, t, hform, hcases⟩ := approximable_classified obstruction_stochastic h
  have ht0 : t false = -1 / 4 := by
    have hh := congrArg Kernel.det (hform false)
    simpa [obstruction] using hh.symm
  have ht1 : t true = 1 / 2 := by
    have hh := congrArg Kernel.det (hform true)
    simpa [obstruction] using hh.symm
  have hp : p = 1 / 3 := by
    have hh := congrArg Kernel.a (hform false)
    simp only [obstruction, spectral, ht0] at hh
    linarith
  rcases hcases with hnon | hsym | ⟨lam, hadm, hl, hu, hpow⟩
  · have := (hnon false).1
    rw [ht0] at this
    norm_num at this
  · have := hsym.1
    rw [hp] at this
    norm_num at this
  · have hmag : |lam| ≤ 1 / 2 := by
      have hh := hadm.2.2.2.2.2
      rw [hp] at hh
      rw [abs_of_neg hu]
      linarith
    rcases hpow true with hz | ⟨m, hm, heq⟩
    · rw [ht1] at hz
      norm_num at hz
    · have hb := positive_power_bound hu (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hmag hm heq (by rw [ht1]; norm_num)
      rw [ht1] at hb
      norm_num at hb

theorem commuting_obstruction :
    (∀ e i j, 0 < (obstruction e).entry i j) ∧
    (obstruction false).mul (obstruction true) = (obstruction true).mul (obstruction false) ∧
    ¬Approximable obstruction :=
  ⟨obstruction_positive, obstruction_commutes, obstruction_not_approximable⟩

end SubdivisionClosure
