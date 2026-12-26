import BookPCA.Polynomials

noncomputable section
open scoped BigOperators Topology
open Filter Polynomial
namespace BookPCA

-- BEGIN CANDIDATE DEFINITIONS
/-- Only used when the rational objective is constant: any feasible sample is enough.
The executable implementation obtains it by real-root sign decomposition. -/
noncomputable def RationalProblem.seed (P : RationalProblem) : Finset ℝ := by
  classical
  exact if h : ∃ s, P.Feasible s then {Classical.choose h} else ∅

/-- Finite exact candidate set. Zero polynomials have no roots in `Polynomial.roots`.
A constant branch contributes one feasible seed, not an infinite stationary set. -/
noncomputable def RationalProblem.candidates (P : RationalProblem) : Finset ℝ := by
  classical
  exact (((P.guards.biUnion (fun p => p.roots.toFinset)) ∪ P.stationary.roots.toFinset) ∪
    (if P.stationary = 0 then P.seed else ∅)).filter P.Feasible
-- END CANDIDATE DEFINITIONS

theorem rational_derivative (P : RationalProblem) (s : ℝ) (hd : P.denominator.eval s ≠ 0) :
    HasDerivAt P.value (P.stationary.eval s / (P.denominator.eval s) ^ 2) s := by
  have h := (P.numerator.hasDerivAt s).div (P.denominator.hasDerivAt s) hd
  unfold RationalProblem.value RationalProblem.stationary
  rw [eval_sub, eval_mul, eval_mul]
  exact h

/-- A feasible branch minimum is a nonzero guard root or a stationary root.
This includes isolated feasible slopes and intersections of several boundaries. -/
theorem rational_minimum_root (P : RationalProblem) (s : ℝ) (hs : P.Feasible s)
    (hd : P.denominator.eval s ≠ 0)
    (hmin : ∀ t, P.Feasible t → P.value s ≤ P.value t) :
    (∃ p ∈ P.guards, p ≠ 0 ∧ p.eval s = 0) ∨ P.stationary.eval s = 0 := by
  classical
  by_cases hb : ∃ p ∈ P.guards, p ≠ 0 ∧ p.eval s = 0
  · exact Or.inl hb
  · have hguard : ∀ᶠ t in 𝓝 s, ∀ p ∈ P.guards, 0 ≤ p.eval t := by
      rw [Filter.eventually_all_finset]
      intro p hp
      by_cases hz : p = 0
      · simp [hz]
      · have hpos : 0 < p.eval s := lt_of_le_of_ne (hs.2 p hp)
          (Ne.symm (fun he => hb ⟨p, hp, hz, he⟩))
        have he : ∀ᶠ t in 𝓝 s, 0 < p.eval t :=
          (isOpen_lt continuous_const p.continuous).mem_nhds
            (show s ∈ {t : ℝ | 0 < p.eval t} from hpos)
        filter_upwards [he] with t ht
        exact le_of_lt ht
    have hn : {t | P.Feasible t} ∈ 𝓝 s := by
      have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝 s := isOpen_Ioi.mem_nhds (show s ∈ Set.Ioi 0 from hs.1)
      filter_upwards [hguard, hpos] with t ht hp
      exact ⟨hp, ht⟩
    have hm : IsMinOn P.value {t | P.Feasible t} s := hmin
    have hz := (hm.isLocalMin hn).hasDerivAt_eq_zero (rational_derivative P s hd)
    exact Or.inr (((div_eq_zero_iff).mp hz).resolve_right (pow_ne_zero 2 hd))

/-- An identically zero stationary polynomial gives a constant objective on all
positive slopes, even if the feasible domain is disconnected. -/
theorem rational_constant (P : RationalProblem) (hden : ∀ s, 0 < s → P.denominator.eval s ≠ 0)
    (hz : P.stationary = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : P.value s = P.value t := by
  have hdiff : DifferentiableOn ℝ P.value (Set.Ioi 0) := by
    intro x hx
    exact (rational_derivative P x (hden x hx)).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv P.value) 0 (Set.Ioi 0) := by
    intro x hx
    have h := (rational_derivative P x (hden x hx)).deriv
    simpa [hz] using h
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hdiff hzero hs ht

/-- Complete finite-candidate coverage, with no generic-position assumptions. -/
theorem finite_candidate_coverage (P : RationalProblem)
    (hden : ∀ s, 0 < s → P.denominator.eval s ≠ 0)
    (s : ℝ) (hs : P.Feasible s) (hmin : ∀ t, P.Feasible t → P.value s ≤ P.value t) :
    ∃ t ∈ P.candidates, P.value t = P.value s := by
  classical
  by_cases hz : P.stationary = 0
  · have hex : ∃ t, P.Feasible t := ⟨s, hs⟩
    let t := Classical.choose hex
    have ht : P.Feasible t := Classical.choose_spec hex
    have hm : t ∈ P.seed := by simp [RationalProblem.seed, hex, t]
    refine ⟨t, ?_, rational_constant P hden hz ht.1 hs.1⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_union_right _ (by simpa [hz] using hm), ht⟩
  · have hr := rational_minimum_root P s hs (hden s hs.1) hmin
    refine ⟨s, ?_, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_union_left _ ?_, hs⟩
    rcases hr with ⟨p, hp, hp0, hps⟩ | hstat
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨p, hp, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hps)⟩
    · apply Finset.mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr hstat)

variable {I K : Type*} [Fintype I] [DecidableEq K]

/-- The finite algebraic search covers an actual global minimum among crossing
lines. Regimes, intercept branches, feasibility and metric loss are all concrete. -/
theorem crossing_candidate_coverage (D : Sample I K) (j k : K)
    (hD : Nonnegative D) (hW : 0 < ∑ i, D.weight i) (b s : ℝ) (hs : 0 < s)
    (hmin : ∀ b' s', 0 < s' → crossingLoss D j k b s ≤ crossingLoss D j k b' s') :
    ∃ (g : I → Side) (br : Branch I) (t : ℝ),
      t ∈ (branchProblem D j k g br).candidates ∧ PageCompatible D j k g ∧
      crossingLoss D j k (branchIntercept D (moments D g) br t) t = crossingLoss D j k b s := by
  classical
  let g := canonicalRegime D j k b s
  have hg := canonical_valid D j k b s
  obtain ⟨br, hv, hbest⟩ := intercept_branch_reduction D j k g b s hD hW hs hg
  have hp := ((regime_interval D j k g b s).mp hg).1
  let P := branchProblem D j k g br
  have hfeas : P.Feasible s := (branch_feasible D j k g br hD.2 hW s hs hp).mpr hv
  have heq : P.value s = crossingLoss D j k b s := by
    rw [branch_metric_value D j k g br hD hW s hs hv]
    exact le_antisymm (hbest b hg) (hmin _ s hs)
  have hpmin : ∀ t, P.Feasible t → P.value s ≤ P.value t := by
    intro t ht
    have hvt := (branch_feasible D j k g br hD.2 hW t ht.1 hp).mp ht
    rw [heq, branch_metric_value D j k g br hD hW t ht.1 hvt]
    exact hmin _ t ht.1
  obtain ⟨t, ht, he⟩ := finite_candidate_coverage P
    (fun t ht => ne_of_gt (branch_denominator_positive D g br hD.2 hW t ht)) s hfeas hpmin
  have hft : P.Feasible t := (Finset.mem_filter.mp ht).2
  have hvt := (branch_feasible D j k g br hD.2 hW t hft.1 hp).mp hft
  refine ⟨g, br, t, ht, hp, ?_⟩
  rw [← branch_metric_value D j k g br hD hW t hft.1 hvt, he, heq]

end BookPCA
end
