module
public import RelativeBlocks.Ideal

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma union_highProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ → Finset ℕ) (M : ℕ) (hM : ∀ᶠ k in atTop, (C k).card ≤ M)
    (E : ℕ → ℕ → Set Ω) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hr0 : ∀ᶠ k in atTop, 0 ≤ r k)
    (ht : ∀ᶠ k in atTop, ∀ b ∈ C k, μ.real (E k b) ≤ r k) :
    ∀ᶠ p in highProb μ, ∀ b ∈ C p.1, p.2 ∉ E p.1 b := by
  apply eventually_highProb.mpr
  have h : Tendsto (fun k => (M:ℝ)*r k) atTop (𝓝 0) := by simpa using hr.const_mul (M:ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [hM,hr0,ht] with k hk hn he
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le (μ := μ) (C k) (E k)).trans ?_)
  · intro w hw
    by_contra h'
    exact hw (fun b hb hwb => h' (Set.mem_iUnion₂.mpr ⟨b,hb,hwb⟩))
  · refine (sum_le_sum he).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hn

/-- `lem:ideal` Convergence of ideal energies for data-dependent bin counts in bounded candidate sets. -/
theorem adaptive_ideal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F)
    (B : ℕ → Ω → ℕ) (C : ℕ → Finset ℕ) (L : ℕ → ℕ) (M : ℕ)
    (hM : ∀ᶠ k in atTop, (C k).card ≤ M)
    (hB : ∀ᶠ p in highProb μ, B p.1 p.2 ∈ C p.1)
    (hL : Tendsto L atTop atTop)
    (hl : ∀ᶠ k in atTop, ∀ b ∈ C k, L k ≤ b) :
    Tendsto (fun p : ℕ × Ω => ideal X p.1 (B p.1 p.2) p.2 / p.1) (highProb μ) (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := fun k : ℕ => (F+3*v^2)/ε^2*(1/(L k:ℝ)+1/(k:ℝ))
  have h1 : Tendsto (fun k => 1/(L k:ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hL).const_div_atTop 1
  have h2 : Tendsto (fun k : ℕ => 1/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (h1.add h2).const_mul ((F+3*v^2)/ε^2)
  have hF := family_nonneg h
  let E := fun k b => {w | ε ≤ |ideal X k b w / k - v|}
  have ht : ∀ᶠ k in atTop, ∀ b ∈ C k, μ.real (E k b) ≤ r k := by
    filter_upwards [hl,eventually_gt_atTop 0,hL.eventually (eventually_gt_atTop 0)] with k hk hk' hv
    intro b hb
    have hb' := hk b hb
    refine (ideal_tail h k b hk' (lt_of_lt_of_le hv hb') ε hε).trans ?_
    unfold r
    gcongr
  have he := union_highProb μ C M hM E r hr
    (Eventually.of_forall fun _ => by unfold r; positivity) ht
  filter_upwards [he,hB] with p hp hp'
  rw [Real.dist_eq]
  exact lt_of_not_ge (hp _ hp')

end RelativeBlocksProof
