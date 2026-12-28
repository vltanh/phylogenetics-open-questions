module
public import RelativeBlocks.Distance
public import RelativeBlocks.TargetDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

/-- `lem:endpoint` The minimum observed length per family tends to the minimum growth factor. -/
theorem minimum_length {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I : Type*} [Fintype I] [Nonempty I] (P : I → ℕ → Ω → ℕ) (Y : I → ℕ → Ω → ℝ)
    (a : I → ℝ) (hp : ∀ i, signModel μ (P i) (Y i)) (hx : ∀ i, lengthLaw μ (P i) (a i)) :
    Tendsto (fun p : ℕ × Ω => (minLeaf P p.1 p.2:ℝ) / p.1)
      (highProb μ) (𝓝 (univ.inf' univ_nonempty a)) := by
  have hl (i : I) := length_limit (P i) (a i) driftRadius (grid_rates 0 0).2.2.2.1
    (observed_drift (hp i) (hx i))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h : ∀ᶠ p in highProb μ, ∀ i, |(P i p.1 p.2:ℝ) / p.1 - a i| < ε :=
    eventually_all.mpr fun i => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hl i) ε hε
  filter_upwards [h] with p hs
  obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' univ_nonempty a
  obtain ⟨j,hj,he'⟩ := exists_mem_eq_inf' (univ_nonempty (α := I)) (fun i => P i p.1 p.2)
  have hv := inf'_le a hj
  rw [he] at hv
  have hu := inf'_le (fun i => P i p.1 p.2) hi
  rw [he'] at hu
  have hu' := div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (Nat.cast_nonneg (α := ℝ) p.1)
  rw [Real.dist_eq,minLeaf,he,he',abs_lt]
  exact ⟨by linarith [(abs_lt.mp (hs j)).1],by linarith [(abs_lt.mp (hs i)).2]⟩

/-- `thm:tree` A reconstruction map with a positive safety radius succeeds with probability tending to one. -/
theorem safety_recovery {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J τ : Type*} [Finite J] (D : J → ℝ) (E : J → ℕ → Ω → ℝ) (NJ : (J → ℝ) → τ)
    (truth : τ) (r : ℝ) (hr : 0 < r)
    (atteson : ∀ x : J → ℝ, (∀ j, |x j - D j| < r/2) → NJ x = truth)
    (lim : ∀ j, TendstoInMeasure μ (E j) atTop (fun _ => D j)) :
    Tendsto (fun k => μ.real {w | NJ (fun j => E j k w) ≠ truth}) atTop (𝓝 0) := by
  refine (eventually_highProb (p := fun p => NJ (fun j => E j p.1 p.2) = truth)).mp ?_
  have h : ∀ᶠ p in highProb μ, ∀ j, |E j p.1 p.2 - D j| < r/2 :=
    eventually_all.mpr fun j => by
      simpa only [Real.dist_eq] using
        Metric.tendsto_nhds.mp (inMeasure_highProb.mp (lim j)) (r/2) (by positivity)
  exact h.mono fun _ hs => atteson _ hs

/-- `thm:tree` Consistency from the family laws and a safety bound for the tree algorithm. -/
theorem tree_recovery {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {I J τ : Type*} [Fintype I] [Nonempty I] [Finite J]
    (P : I → ℕ → Ω → ℕ) (Y : I → ℕ → Ω → ℝ) (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i, signModel μ (P i) (Y i)) (hx : ∀ i, lengthLaw μ (P i) (a i))
    (u v : J → I) (left right : J → List Branch) (m : J → ℝ) (hm : ∀ j, 0 < m j)
    (hu : ∀ j, a (u j) = m j * growth (left j))
    (hv : ∀ j, a (v j) = m j * growth (right j))
    (h : ∀ j, pairLaw μ (family (P (u j)) (Y (u j))) (family (P (v j)) (Y (v j)))
      (a (u j)) (a (v j)) (m j * signal (left j) * signal (right j)))
    (NJ : (J → ℝ) → τ) (truth : τ) (r : ℝ) (hr : 0 < r)
    (atteson : ∀ x : J → ℝ, (∀ j, |x j - pathLength (left j ++ right j)| < r/2) → NJ x = truth) :
    Tendsto (fun k => μ.real {w | NJ (fun j =>
      inferred (minLeaf P) (P (u j)) (P (v j)) (Y (u j)) (Y (v j)) k w) ≠ truth})
      atTop (𝓝 0) := by
  have h₀ := (lt_inf'_iff univ_nonempty (f := a)).mpr (fun i _ => ha i)
  refine safety_recovery _ (fun j => inferred (minLeaf P) (P (u j)) (P (v j))
    (Y (u j)) (Y (v j))) NJ truth r hr atteson fun j => ?_
  exact pair_path_limit _ _ _ _ (m j) (hm j) (left j) (right j) (hp _) (hp _)
    (by rw [← hu j]; exact hx _) (by rw [← hv j]; exact hx _)
    (by rw [← hu j,← hv j]; exact h j) (minLeaf P) _ h₀ (minimum_length P Y a hp hx)

end RelativeBlocksProof
