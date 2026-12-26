module
public import RelativeBlocks.Converge
public import RelativeBlocks.Branch

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

/-- `thm:convergence` Consistency of the cosine using the observed bin count. -/
theorem cosine_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (a d c : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P a) (hy : lengthLaw μ Q d)
    (h : pairLaw μ (family P Y) (family Q Z) a d c)
    (ℓ : ℕ → Ω → ℕ) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hl : Tendsto (fun p : ℕ × Ω => (ℓ p.1 p.2 : ℝ) / p.1) (highProb μ) (𝓝 m₀)) :
    Tendsto (fun p : ℕ × Ω => estimate ℓ P Q Y Z p.1 p.2) (highProb μ) (𝓝 (c / Real.sqrt (a*d))) := by
  obtain ⟨g,hg⟩ := grid_membership ℓ m₀ hm₀ hl
  let B := fun k w => binsFor (ℓ k w)
  obtain ⟨h1,h2,h3⟩ := measured_limits P Q Y Z a d c ha hd hp hq hx hy h B g hg
  refine (h3.div (h1.mul h2).sqrt (by positivity)).congr' ?_
  filter_upwards [(highProb_fst μ).eventually (eventually_gt_atTop 0)] with p hk
  change 0 < p.1 at hk
  have hk' : 0 < (p.1:ℝ) := by positivity
  simp only [Pi.div_apply,estimate,B,cosine,scaled_sqrt _ _ _ (energy_nonneg ..) (energy_nonneg ..),
    div_div_div_cancel_right₀ hk'.ne']

lemma rate_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P Q : ℕ → Ω → ℕ} {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (h1 : Tendsto (fun p : ℕ × Ω => (P p.1 p.2:ℝ) / p.1) (highProb μ) (𝓝 a))
    (h2 : Tendsto (fun p : ℕ × Ω => (Q p.1 p.2:ℝ) / p.1) (highProb μ) (𝓝 d)) :
    Tendsto (fun p : ℕ × Ω => rateFloor (P p.1 p.2) (Q p.1 p.2)) (highProb μ) (𝓝 0) := by
  have hn := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (highProb_fst μ)
  have h := hn.div (h1.mul h2).sqrt (by positivity)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [(highProb_fst μ).eventually (eventually_gt_atTop 0)] with p hk
  change 0 < p.1 at hk
  have hk' : 0 < (p.1:ℝ) := by positivity
  simp only [Pi.div_apply,Function.comp_apply,rateFloor,
    scaled_sqrt _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _),div_div_div_cancel_right₀ hk'.ne']

/-- `thm:convergence` Clipping and the logarithm preserve consistency at a positive correlation. -/
theorem distance_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (a d c : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P a) (hy : lengthLaw μ Q d)
    (h : pairLaw μ (family P Y) (family Q Z) a d c)
    (ℓ : ℕ → Ω → ℕ) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hl : Tendsto (fun p : ℕ × Ω => (ℓ p.1 p.2 : ℝ) / p.1) (highProb μ) (𝓝 m₀))
    (hc : 0 < c / Real.sqrt (a*d)) (hc' : c / Real.sqrt (a*d) ≤ 1) :
    TendstoInMeasure μ (inferred ℓ P Q Y Z) atTop (fun _ => -Real.log (c / Real.sqrt (a*d))) := by
  have h1 := length_limit P a driftRadius (grid_rates 0 0).2.2.2.1 (observed_drift hp hx)
  have h2 := length_limit Q d driftRadius (grid_rates 0 0).2.2.2.1 (observed_drift hq hy)
  have h3 := cosine_limit P Q Y Z a d c ha hd hp hq hx hy h ℓ m₀ hm₀ hl
  have h4 := (tendsto_const_nhds (x := (1:ℝ))).min ((rate_limit ha hd h1 h2).max h3)
  rw [max_eq_right hc.le,min_eq_right hc'] at h4
  refine inMeasure_highProb.mpr ((h4.log hc.ne').neg.congr' ?_)
  filter_upwards [h1.eventually (lt_mem_nhds ha), h2.eventually (lt_mem_nhds hd)] with p hP hQ
  change 0 < (P p.1 p.2:ℝ) / p.1 at hP
  change 0 < (Q p.1 p.2:ℝ) / p.1 at hQ
  have hp' : P p.1 p.2 ≠ 0 := by intro e; simp [e] at hP
  have hq' : Q p.1 p.2 ≠ 0 := by intro e; simp [e] at hQ
  simp [inferred,hp',hq']

/-- `thm:convergence` The limiting distance of a pair is the sum of its branch lengths. -/
theorem pair_path_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (m : ℝ) (hm : 0 < m)
    (left right : List Branch)
    (hp : signModel μ P Y) (hq : signModel μ Q Z) (hx : lengthLaw μ P (m * growth left))
    (hy : lengthLaw μ Q (m * growth right))
    (h : pairLaw μ (family P Y) (family Q Z) (m * growth left) (m * growth right)
      (m * signal left * signal right))
    (ℓ : ℕ → Ω → ℕ) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hl : Tendsto (fun p : ℕ × Ω => (ℓ p.1 p.2 : ℝ) / p.1) (highProb μ) (𝓝 m₀)) :
    TendstoInMeasure μ (inferred ℓ P Q Y Z) atTop (fun _ => pathLength (left ++ right)) := by
  have hn := normalized_path m hm left right
  have hv := distance_limit P Q Y Z _ _ _ (mul_pos hm (growth_pos left))
    (mul_pos hm (growth_pos right)) hp hq hx hy h ℓ m₀ hm₀ hl
    (by rw [hn]; exact Real.exp_pos _)
    (by rw [hn,Real.exp_le_one_iff]; exact neg_nonpos.mpr (path_nonneg _))
  simpa only [hn,Real.log_exp,neg_neg] using hv

end RelativeBlocksProof
