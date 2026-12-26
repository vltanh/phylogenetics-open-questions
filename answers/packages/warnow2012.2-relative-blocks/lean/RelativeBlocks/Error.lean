module
public import RelativeBlocks.SignTail
public import RelativeBlocks.Adaptive
public import RelativeBlocks.Bins

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma selected_ideal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {v F : ℝ} (h : families μ X v F)
    (B : ℕ → Ω → ℕ) (d : ℕ)
    (hB : ∀ᶠ p in highProb μ, B p.1 p.2 ∈ gridSet d p.1) :
    Tendsto (fun p : ℕ × Ω => ideal X p.1 (B p.1 p.2) p.2 / p.1) (highProb μ) (𝓝 v) := by
  obtain ⟨hc,hl,hg,_⟩ := grid_rates d 0
  exact adaptive_ideal h B (gridSet d) _ _ (Eventually.of_forall hc) hB hl
    (hg.mono (fun _ hk b hb => (hk b hb).1))

lemma discrepancy_nonneg {Ω : Type*} (P : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ) (k b : ℕ) (w : Ω) :
    0 ≤ discrepancy P Y k b w := by unfold discrepancy energy; exact sum_nonneg fun _ _ => sq_nonneg _

/-- `thm:convergence` Endpoint errors vanish in mean square per ancestral family, in probability. -/
theorem selected_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℕ → Ω → ℕ} {Y : ℕ → Ω → ℝ} (h : signModel μ P Y)
    (m : ℝ) (hm : 0 < m) (B : ℕ → Ω → ℕ) (d : ℕ)
    (hB : ∀ᶠ p in highProb μ, B p.1 p.2 ∈ gridSet d p.1)
    (hd : ∀ᶠ p in highProb μ, ∀ i ≤ p.1, |(P i p.2:ℝ) - m*i| ≤ driftRadius p.1) :
    Tendsto (fun p : ℕ × Ω => discrepancy P Y p.1 (B p.1 p.2) p.2 / p.1)
      (highProb μ) (𝓝 0) := by
  obtain ⟨hc,hl,hg,_,hr⟩ := grid_rates d m
  let D := fun k => 2*driftRadius k + m + 1
  have hD (k) : 0 ≤ D k := by unfold D driftRadius; positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := fun k => 2*gridUpper d k*D k / (ε*k)
  let E := fun k b => {w | closeCuts k b (fun i => P i w) (D k) ∧ ε*k ≤ discrepancy P Y k b w}
  have hlim : Tendsto r atTop (𝓝 0) := by
    have h' := hr.const_mul (2/ε)
    rw [mul_zero] at h'
    exact h'.congr' (Eventually.of_forall (fun k => by unfold r D; ring))
  have hn : ∀ᶠ k in atTop, 0 ≤ r k :=
    Eventually.of_forall fun k => by unfold r D gridUpper driftRadius; positivity
  have ht : ∀ᶠ k in atTop, ∀ b ∈ gridSet d k, μ.real (E k b) ≤ r k := by
    filter_upwards [hg,hl.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with k hk hp hk'
    intro b hb
    obtain ⟨hl',hu⟩ := hk b hb
    refine (discrepancy_tail h k b (lt_of_lt_of_le hp hl') _ _ (hD k)
      (show 0 < ε*k by positivity)).trans ?_
    unfold r
    have := hD k
    gcongr
  have he := union_highProb μ (gridSet d) _ (Eventually.of_forall hc) E r hlim hn ht
  filter_upwards [he,hB,hd,(highProb_fst μ).eventually (eventually_gt_atTop 0)] with p hp hpb hp' hk
  have hk' : 0 < (p.1:ℝ) := by exact_mod_cast hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (discrepancy_nonneg ..) hk'.le),
    div_lt_iff₀ hk']
  have hb : 0 < B p.1 p.2 := by
    obtain ⟨i,_,hi⟩ := mem_image.mp hpb
    rw [← hi]; unfold gridPower; positivity
  exact lt_of_not_ge (fun hbad => hp _ hpb
    ⟨fun j hj => cut_drift _ _ j hb hj _ m _ hm.le hp',hbad⟩)

end RelativeBlocksProof
