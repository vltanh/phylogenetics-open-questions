module
public import FastMulRFS.CounterexampleGap

@[expose] public section

namespace FastMulRFS.Counterexample

open scoped BigOperators

/-- An RF score is the sum of the literal surviving internal split indicators. -/
theorem score_as_split_sum (A : Finset Split) (o : Observation Split)
    (R : Finset Taxon) (h : ValidAt o R) :
    (score A o : ℝ) = ∑ s ∈ restricted A R, indicator (s ∈ o.splits) := by
  classical
  have he : (A.image o.project) ∩ o.splits =
      (restricted A R).filter (fun s => s ∈ o.splits) := by
    ext s
    simp only [Finset.mem_inter,Finset.mem_filter,restricted,h.1]
    constructor
    · rintro ⟨ha,hs⟩
      exact ⟨⟨ha,h.2 s hs⟩,hs⟩
    · rintro ⟨⟨ha,_⟩,hs⟩
      exact ⟨ha,hs⟩
  unfold score
  rw [he]
  calc
    _ = ∑ s ∈ restricted A R, if s ∈ o.splits then (1 : ℝ) else 0 :=
      Finset.natCast_card_filter (R := ℝ) (fun s => s ∈ o.splits) (restricted A R)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s ∈ o.splits <;> simp [indicator, hs]

variable {Ω : Type*} [Fintype Ω]

theorem slice_score_marginals (μ : FamilyLaw Ω) (P : Ω → Prop)
    (obs : Ω → Observation Split) (A : Finset Split) (R : Finset Taxon)
    (hvalid : ∀ x, P x → ValidAt (obs x) R) :
    sliceScore μ P obs A = ∑ s ∈ restricted A R, sliceMarginal μ P obs s := by
  classical
  have hp : ∀ x, μ.mass x*indicator (P x)*(score A (obs x) : ℝ) =
      ∑ s ∈ restricted A R, μ.mass x*indicator (P x ∧ s ∈ (obs x).splits) := by
    intro x
    by_cases hx : P x
    · rw [score_as_split_sum A (obs x) R (hvalid x hx)]
      simp only [indicator,hx,true_and,ite_true,mul_one,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : s ∈ (obs x).splits <;> simp [hs]
    · simp [indicator,hx]
  unfold sliceScore sliceMarginal eventMass
  simp_rw [hp]
  exact Finset.sum_comm

/-- Exchangeability supplies one common pair-split marginal. The equality
of the two candidate scores is then a finite restriction calculation. -/
theorem partial_slice_cancellation (μ : FamilyLaw Ω) (P : Ω → Prop)
    (obs : Ω → Observation Split) (R : Finset Taxon) (hR : R ⊆ ingroup)
    (hcard : R.card ≤ 5) (hvalid : ∀ x, P x → ValidAt (obs x) R)
    (κ : ℝ) (hmarg : ∀ s, s ∈ restricted trueSplits R ∪ restricted rivalSplits R →
      sliceMarginal μ P obs s = κ) :
    sliceScore μ P obs rivalSplits - sliceScore μ P obs trueSplits = 0 := by
  classical
  rw [slice_score_marginals μ P obs rivalSplits R hvalid,
    slice_score_marginals μ P obs trueSplits R hvalid]
  have hT : (∑ s ∈ restricted trueSplits R, sliceMarginal μ P obs s) =
      (restricted trueSplits R).card*κ := by
    calc
      _ = ∑ _s ∈ restricted trueSplits R, κ := by
        exact Finset.sum_congr rfl (fun s hs => hmarg s (Finset.mem_union_left _ hs))
      _ = _ := by simp
  have hB : (∑ s ∈ restricted rivalSplits R, sliceMarginal μ P obs s) =
      (restricted rivalSplits R).card*κ := by
    calc
      _ = ∑ _s ∈ restricted rivalSplits R, κ := by
        exact Finset.sum_congr rfl (fun s hs => hmarg s (Finset.mem_union_right _ hs))
      _ = _ := by simp
  rw [hT,hB,(partial_split_histograms R hR hcard).1]
  ring

section
attribute [local instance] Classical.propDecidable

theorem slice_difference (μ : FamilyLaw Ω) (P : Ω → Prop)
    (obs : Ω → Observation Split) :
    (∑ x, μ.mass x*(if P x then (scoreDifference (obs x) : ℝ) else 0)) =
      sliceScore μ P obs rivalSplits - sliceScore μ P obs trueSplits := by
  classical
  unfold sliceScore
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [indicator,hx,scoreDifference,Int.cast_sub]
  ring

/-- Partition the partial-family contribution by the actual retained
species set. Exchangeability is used only within each such class. Formal part of `lem:yhk`. -/
theorem partial_exchangeable_cancellation (μ : FamilyLaw Ω) (P : Ω → Prop)
    (obs : Ω → Observation Split) (present : Ω → Finset Taxon)
    (hsmall : ∀ x, P x → present x ⊆ ingroup ∧ (present x).card ≤ 5)
    (hvalid : ∀ x, P x → ValidAt (obs x) (present x))
    (hmarg : ∀ R : Finset Taxon, R ⊆ ingroup → R.card ≤ 5 → ∃ κ : ℝ,
      ∀ s, s ∈ restricted trueSplits R ∪ restricted rivalSplits R →
        sliceMarginal μ (fun x => P x ∧ present x = R) obs s = κ) :
    (∑ x, μ.mass x*(if P x then (scoreDifference (obs x) : ℝ) else 0)) = 0 := by
  classical
  let decideSlice (R : Finset Taxon) (x : Ω) : Decidable (P x ∧ present x = R) :=
    Classical.propDecidable _
  have hs : ∀ R : Finset Taxon,
      (∑ x, μ.mass x*(if P x ∧ present x = R then
        (scoreDifference (obs x) : ℝ) else 0)) = 0 := by
    intro R
    by_cases hR : R ⊆ ingroup ∧ R.card ≤ 5
    · obtain ⟨κ,hκ⟩ := hmarg R hR.1 hR.2
      rw [slice_difference μ (fun x => P x ∧ present x = R) obs]
      apply partial_slice_cancellation μ _ obs R hR.1 hR.2 _ κ hκ
      intro x hx
      simpa only [← hx.2] using hvalid x hx.1
    · apply Finset.sum_eq_zero
      intro x _
      have hn : ¬ (P x ∧ present x = R) := by
        rintro ⟨hp,he⟩
        apply hR
        simpa [he] using hsmall x hp
      simp [hn]
  have hpartition : (∑ x, μ.mass x*(if P x then
      (scoreDifference (obs x) : ℝ) else 0)) =
      ∑ R : Finset Taxon, ∑ x, μ.mass x*(if P x ∧ present x = R then
        (scoreDifference (obs x) : ℝ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x <;> simp [hx]
  rw [hpartition]
  simp_rw [hs]
  simp

end

set_option maxRecDepth 100000 in
/-- The concrete six-species score difference contains exactly the two
split indicators counted in yule_six_counts. Formal part of `lem:yhk`. -/
theorem full_six_score_difference (o : Observation Split) (h : ValidAt o ingroup) :
    (scoreDifference o : ℝ) = indicator (splitTwo ∈ o.splits) -
      indicator (splitThree ∈ o.splits) := by
  have hT : restricted trueSplits ingroup =
      {({{0,1},{2,3,4,5}} : Split),splitThree,{{0,1,2,3},{4,5}}} := by decide
  have hB : restricted rivalSplits ingroup =
      {({{0,1},{2,3,4,5}} : Split),splitTwo,{{0,1,2,3},{4,5}}} := by decide
  have ht := score_as_split_sum trueSplits o ingroup h
  have hb := score_as_split_sum rivalSplits o ingroup h
  rw [hT] at ht
  rw [hB] at hb
  have hn1 : ({{0,1},{2,3,4,5}} : Split) ≠ splitThree := by decide
  have hn2 : ({{0,1},{2,3,4,5}} : Split) ≠ splitTwo := by decide
  have hn3 : ({{0,1},{2,3,4,5}} : Split) ≠ {{0,1,2,3},{4,5}} := by decide
  have hn4 : splitThree ≠ ({{0,1,2,3},{4,5}} : Split) := by decide
  have hn5 : splitTwo ≠ ({{0,1,2,3},{4,5}} : Split) := by decide
  simp [hn1,hn2,hn3,hn4,hn5] at ht hb
  simp only [scoreDifference,Int.cast_sub,Int.cast_natCast]
  linarith

section
attribute [local instance] Classical.propDecidable

/-- Exact marginal probabilities from the 2700 YHK histories and the
6!/6^6 distinct-mark probability give the sixth-count contribution. Formal part of `lem:yhk`. -/
theorem full_six_expectation (μ : FamilyLaw Ω) (P : Ω → Prop)
    (obs : Ω → Observation Split) (t r : ℝ)
    (hvalid : ∀ x, P x → ValidAt (obs x) ingroup)
    (hTwo : sliceMarginal μ P obs splitTwo =
      t*(1-r)*r^5*((Nat.factorial 6 : ℝ)/6^6)*((sixCount splitTwo false : ℝ)/yuleSix.length))
    (hThree : sliceMarginal μ P obs splitThree =
      t*(1-r)*r^5*((Nat.factorial 6 : ℝ)/6^6)*((sixCount splitThree false : ℝ)/yuleSix.length)) :
    (∑ x, μ.mass x*(if P x then (scoreDifference (obs x) : ℝ) else 0)) =
      t*(1-r)*r^5/972 := by
  classical
  have hp : ∀ x, μ.mass x*(if P x then (scoreDifference (obs x) : ℝ) else 0) =
      μ.mass x*indicator (P x ∧ splitTwo ∈ (obs x).splits) -
      μ.mass x*indicator (P x ∧ splitThree ∈ (obs x).splits) := by
    intro x
    by_cases hx : P x
    · rw [ite_eq_left hx,full_six_score_difference (obs x) (hvalid x hx)]
      simp [indicator,hx,mul_sub]
    · simp [indicator,hx]
  simp_rw [hp]
  rw [Finset.sum_sub_distrib]
  change sliceMarginal μ P obs splitTwo - sliceMarginal μ P obs splitThree = _
  rw [hTwo,hThree]
  rcases yule_six_counts with ⟨h0,h1,h2,_,_⟩
  norm_num [h0,h1,h2]
  ring

end

end FastMulRFS.Counterexample
