module
public import YuleFit.MomentCurveLimits
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

lemma moment_curve_above_left (f θ : ℝ) (hf : 0<f) (hf1 : f<1)
    (hθ : 0<θ) (hs : θ < momentShapeBound f) : 1/f < momentCurveMean f θ := by
  have mono := moment_curve_strictMono f hf hf1
  have weak (y : ℝ) (hy : y ∈ Set.Ioo 0 (momentShapeBound f)) : 1/f≤ momentCurveMean f y := by
    letI : NeBot (nhdsWithin 0 (Set.Ioo 0 (momentShapeBound f))) :=
      left_nhdsWithin_Ioo_neBot (moment_bound_positive f hf hf1)
    apply le_of_tendsto (moment_curve_left_limit f hf hf1)
    have ey : ∀ᶠ x in nhdsWithin 0 (Set.Ioo 0 (momentShapeBound f)), x<y :=
      nhdsWithin_le_nhds (Iio_mem_nhds hy.1)
    filter_upwards [self_mem_nhdsWithin,ey] with x hx hxy
    exact (mono hx hy hxy).le
  exact (weak (θ/2) ⟨by linarith,by linarith⟩).trans_lt
    (mono ⟨by linarith,by linarith⟩ ⟨hθ,hs⟩ (by linarith))

lemma moment_curve_below_right (f θ : ℝ) (hf : 0<f) (hf1 : f<1)
    (hθ : 0<θ) (hs : θ < momentShapeBound f) (bound : 1 < momentShapeBound f) :
    momentCurveMean f θ < momentShapeBound f/(momentShapeBound f-1) := by
  have mono := moment_curve_strictMono f hf hf1
  have weak (y : ℝ) (hy : y ∈ Set.Ioo 0 (momentShapeBound f)) :
      momentCurveMean f y≤ momentShapeBound f/(momentShapeBound f-1) := by
    letI : NeBot (nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f))) :=
      right_nhdsWithin_Ioo_neBot (moment_bound_positive f hf hf1)
    apply ge_of_tendsto (moment_curve_right_finite f hf hf1 bound)
    have ey : ∀ᶠ x in nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f)), y<x :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hy.2)
    filter_upwards [self_mem_nhdsWithin,ey] with x hx hxy
    exact (mono hy hx hxy).le
  exact (mono ⟨hθ,hs⟩ ⟨by linarith,by linarith⟩
    (by linarith : θ<(θ+momentShapeBound f)/2)).trans_le
      (weak ((θ+momentShapeBound f)/2) ⟨by linarith,by linarith⟩)

lemma moment_curve_range (f M : ℝ) (hf : 0<f) (hf1 : f<1) :
    (∃ θ ∈ Set.Ioo 0 (momentShapeBound f),momentCurveMean f θ=M) ↔
      1/f<M ∧ (momentShapeBound f≤1 ∨ M< momentShapeBound f/(momentShapeBound f-1)) := by
  constructor
  · rintro ⟨θ,hθ,rfl⟩
    refine ⟨moment_curve_above_left f θ hf hf1 hθ.1 hθ.2,?_⟩
    by_cases hs : momentShapeBound f≤1
    · exact Or.inl hs
    · exact Or.inr (moment_curve_below_right f θ hf hf1 hθ.1 hθ.2 (lt_of_not_ge hs))
  · rintro ⟨lo,hi⟩
    letI : NeBot (nhdsWithin 0 (Set.Ioo 0 (momentShapeBound f))) :=
      left_nhdsWithin_Ioo_neBot (moment_bound_positive f hf hf1)
    letI : NeBot (nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f))) :=
      right_nhdsWithin_Ioo_neBot (moment_bound_positive f hf hf1)
    have cont : ContinuousOn (momentCurveMean f) (Set.Ioo 0 (momentShapeBound f)) := by
      intro θ hθ
      exact (moment_curve_gradient f θ hf hf1 hθ.1 hθ.2).continuousAt.continuousWithinAt
    by_cases hs : momentShapeBound f≤1
    · exact isPreconnected_Ioo.intermediate_value_Ioi
        (l₁ := nhdsWithin 0 (Set.Ioo 0 (momentShapeBound f)))
        (l₂ := nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f)))
        inf_le_right inf_le_right cont
        (moment_curve_left_limit f hf hf1) (moment_curve_right_infinite f hf hf1 hs) lo
    · have upper : M < momentShapeBound f/(momentShapeBound f-1) := hi.resolve_left hs
      exact isPreconnected_Ioo.intermediate_value_Ioo
        (l₁ := nhdsWithin 0 (Set.Ioo 0 (momentShapeBound f)))
        (l₂ := nhdsWithin (momentShapeBound f) (Set.Ioo 0 (momentShapeBound f)))
        inf_le_right inf_le_right cont
        (moment_curve_left_limit f hf hf1) (moment_curve_right_finite f hf hf1 (lt_of_not_ge hs)) ⟨lo,upper⟩

lemma moment_range_core (f M : ℝ) (hf : 0<f) (hf1 : f<1) :
    ((∃ p : ℝ × ℝ,isMoment f M p) ↔
      1/f<M ∧ (f/(1-f)≤1 ∨ M<(f/(1-f))/(f/(1-f)-1))) ∧
    Set.Subsingleton {p | isMoment f M p} := by
  constructor
  · change (∃ p : ℝ × ℝ,isMoment f M p) ↔
      1/f<M ∧ (momentShapeBound f≤1 ∨ M < momentShapeBound f/(momentShapeBound f-1))
    rw [← moment_curve_range f M hf hf1]
    constructor
    · rintro ⟨⟨a,θ⟩,ha,hb,hθ,hf',hM⟩
      obtain ⟨hs,rfl⟩ := moment_representation f a θ hf1 ha hθ hf'
      exact ⟨θ,⟨hθ,hs⟩,hM⟩
    · rintro ⟨θ,hθ,hM⟩
      obtain ⟨ha,hb⟩ := moment_cutoff_valid f θ hf hf1 hθ.1 hθ.2
      exact ⟨(momentCutoff f θ,θ),ha,hb,hθ.1,
        moment_cutoff_singleton f θ hf1 hθ.1.le hθ.2,hM⟩
  · rintro ⟨a,θ⟩ ⟨ha,hb,hθ,hf',hM⟩ ⟨b,κ⟩ ⟨hc,hd,hκ,hf'',hN⟩
    obtain ⟨hs,ea⟩ := moment_representation f a θ hf1 ha hθ hf'
    obtain ⟨ht,eb⟩ := moment_representation f b κ hf1 hc hκ hf''
    have same : θ=κ := (moment_curve_strictMono f hf hf1).injOn ⟨hθ,hs⟩ ⟨hκ,ht⟩
      (by simpa only [momentCurveMean,← ea,← eb] using hM.trans hN.symm)
    apply Prod.ext
    · rw [ea,eb,same]
    · exact same

end YuleFit
