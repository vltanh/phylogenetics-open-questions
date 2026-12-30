module

public import BlobQueries.SampleDefs
public import BlobQueries.Inference
public import BlobQueries.Concentration

@[expose] public section

noncomputable section

namespace BlobQueries.Consensus

open Finset

variable {α H : Type} [DecidableEq α]

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {M : ℕ} {F : H → Tree α} {p : QuartetRequest α → ConcordanceFactors}
variable {r s : α} {xs : List α} {X : QuartetRequest α → Fin 3 → Fin M → Ω → ℝ}

/-- `thm:statistics` Trace-local sampling hypotheses suffice for the guarded estimator. -/
theorem sample_bound [Policy α] [Nonempty H] (hp : Strict F p) (hnd : (r :: s :: xs).Nodup)
    (hM : 0 < M) (hobs : Observations μ p (reference p r s xs) X)
    (γ ε τ : ℝ) (hε : 0 ≤ ε)
    (hsep : ∀ q ∈ reference p r s xs, CFSeparated γ (p q))
    (hlow : 2 * ε ≤ τ) (hhigh : τ + 2 * ε ≤ γ) :
    risk μ F r s xs X τ ≤ 6 * ((reference p r s xs).length : ℝ) *
      Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  let qs := reference p r s xs
  let bad : Set Ω := {ω | ∃ i : Fin qs.length, ∃ j : Fin 3,
    ε ≤ |empiricalCF X ω (qs.get i) j - p (qs.get i) j|}
  have htail : μ.real bad ≤ 6 * (qs.length : ℝ) * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
    have h := cf_uniform_concentration (Q := Fin qs.length) hM (fun i => X (qs.get i))
      (fun i => p (qs.get i)) (fun i => hobs.indep _ (qs.get_mem i))
      (fun i => hobs.meas _ (qs.get_mem i)) (fun i => hobs.bounded _ (qs.get_mem i))
      (fun i => hobs.mean _ (qs.get_mem i)) hε
    simpa only [bad, empiricalCF, Fintype.card_fin] using h
  have he := (exactCF_tree hp r s xs hnd).1
  refine LE.le.trans (measureReal_mono ?_) htail
  intro ω hbad
  by_contra hn
  have herr : ∀ q ∈ qs, ∀ j, |empiricalCF X ω q j - p q j| < ε :=
    (List.forall_mem_iff_get (l := qs)
      (p := fun q => ∀ j, |empiricalCF X ω q j - p q j| < ε)).mpr
      fun i j => lt_of_not_ge (fun h => hn ⟨i, j, h⟩)
  have heq := evalOracle_replay (fun q => exactCF (p q))
    (fun q => thresholdCF τ (empiricalCF X ω q)) (estimate r s xs) (by
      rw [he]
      intro q hq
      exact thresholdCF_stable (p q) _ γ ε τ (hsep q hq) (herr q hq) hlow hhigh)
  exact hbad (congrArg OracleRun.value (heq.trans he))

/-- `thm:statistics` The empirical consensus estimator has a deterministic cap and finite-sample guarantee. -/
theorem empirical_tree [Policy α] [Nonempty H] (hp : Strict F p) (hnd : (r :: s :: xs).Nodup)
    (hM : 0 < M) (hobs : Observations μ p (reference p r s xs) X)
    (γ : ℝ) (hγ : 0 < γ) (hsep : ∀ q ∈ reference p r s xs, CFSeparated γ (p q)) :
    (∀ O : QuartetRequest α → Answer,
      let R := evalOracle O (estimate r s xs)
      (∀ q ∈ R.queries, q.Valid) ∧ R.queries.length ≤ budget (xs.length + 2)) ∧
    risk μ F r s xs X (γ / 2) ≤
      6 * (budget (xs.length + 2) : ℝ) * Real.exp (-(M : ℝ) * γ ^ 2 / 8) := by
  refine ⟨fun O => guard_bounds O _ _, ?_⟩
  have h := sample_bound hp hnd hM hobs γ (γ / 4) (γ / 2) (by linarith) hsep
    (by linarith) (by linarith)
  rw [show -2 * (M : ℝ) * (γ / 4) ^ 2 = -(M : ℝ) * γ ^ 2 / 8 by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (exactCF_tree hp r s xs hnd).2)
      (by norm_num)) (Real.exp_pos _).le)

omit [DecidableEq α] in
theorem margin_exists (p : QuartetRequest α → ConcordanceFactors)
    (qs : List (QuartetRequest α)) :
    ∃ γ > 0, ∀ q ∈ qs, CFSeparated γ (p q) := by
  let gap (v : Fin qs.length × Fin 3 × Fin 3) :=
    |p (qs.get v.1) v.2.1 - p (qs.get v.1) v.2.2|
  let U := Finset.univ.filter (fun v => 0 < gap v)
  have aux : ∃ γ > 0, ∀ v, 0 < gap v → γ ≤ gap v := by
    by_cases hn : U.Nonempty
    · obtain ⟨v, hv, hm⟩ := exists_min_image U gap hn
      exact ⟨gap v, (mem_filter.mp hv).2, fun w hw => hm _ (mem_filter.mpr ⟨mem_univ _, hw⟩)⟩
    exact ⟨1, one_pos, fun v hv => (hn ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩).elim⟩
  obtain ⟨γ, hγ, hm⟩ := aux
  refine ⟨γ, hγ, ?_⟩
  rw [List.forall_mem_iff_get]
  intro n i j hij
  exact hm (n, i, j) (abs_pos.mpr (sub_ne_zero.mpr hij))

theorem threshold_rate (M : ℕ) (hM : 0 < M) :
    -2 * (M : ℝ) * (threshold M / 2) ^ 2 = -(Real.sqrt (M : ℝ) / 2) := by
  have hp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM : (0 : ℝ) < M)
  rw [threshold, div_pow, inv_pow, Real.sq_sqrt hp.le]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg M)]

/-- `cor:consistent` A vanishing threshold gives consistency without a known gap. -/
theorem consistent [Policy α] [Nonempty H] (hp : Strict F p) (hnd : (r :: s :: xs).Nodup)
    (data : (m : ℕ) → QuartetRequest α → Fin 3 → Fin m → Ω → ℝ)
    (hobs : ∀ m > 0, Observations μ p (reference p r s xs) (data m)) :
    Tendsto (fun m => risk μ F r s xs (data m) (threshold m)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hsep⟩ := margin_exists p (reference p r s xs)
  have hs : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto threshold atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hs)
  have he : Tendsto (fun m : ℕ => Real.exp (-(Real.sqrt (m : ℝ) / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hs.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  let C := 6 * ((reference p r s xs).length : ℝ)
  have hu : Tendsto (fun m : ℕ => C * Real.exp (-(Real.sqrt (m : ℝ) / 2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hu
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const (half_pos hγ)]
    with m hm hsmall
  have hn : 0 ≤ threshold m := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h := sample_bound hp hnd hm (hobs m hm) γ (threshold m / 2) (threshold m)
    (by linarith) hsep (by linarith) (by linarith)
  rw [threshold_rate m hm] at h
  exact h

end BlobQueries.Consensus
