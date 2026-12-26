module
public import F81Alignment.Splitting
@[expose] public section
noncomputable section
namespace F81Alignment
variable {τ σ : Type} [Fintype σ] [DecidableEq σ]

@[simp] theorem zero_idempotent (t : Tree τ) : t.zero.zero = t.zero := by
  induction t <;> simp_all [Tree.zero]

theorem covers_of_zero_eq (t u : Tree τ) (h : t.zero = u.zero) (hu : Covers u) :
    Covers t := by
  intro i
  have hleaf := congrArg Tree.leaves h
  simp only [zero_leaves] at hleaf
  exact hleaf.symm ▸ hu i

/-- Exact equality of upper-bound sets for the complete likelihood optimization problems.
This includes optimization over all alignments of the given unaligned data. -/
theorem topology_bounds_iff (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (data : τ → List σ) (t u : Tree τ) (ht : Covers t) (hu : Covers u) (M : ℝ) :
    IsLikelihoodBound π data t M ↔ IsLikelihoodBound π data u M := by
  have one (t u : Tree τ) (ht : Covers t) (hu : Covers u)
      (H : IsLikelihoodBound π data t M) : IsLikelihoodBound π data u M := by
    intro A v hA hv hvu
    have hcv := covers_of_zero_eq v u hvu hu
    have hd := universal_domination π alphabet hn ha A v t hv hcv ht
    apply hd.2.trans
    apply H (split alphabet A) t.zero
    · intro i
      exact (hd.1 i).trans (hA i)
    · exact zero_valid t
    · exact zero_idempotent t
  exact ⟨one t u ht hu, one u t hu ht⟩

/-- Excluding entirely gapped columns does not change any optimization upper bound. -/
theorem bounds_iff_no_allgap (π : Stationary σ) (data : τ → List σ)
    (topology : Tree τ) (M : ℝ) :
    IsLikelihoodBound π data topology M ↔
      ∀ (A : Alignment τ σ) (t : Tree τ), Fits A data → HasNoAllGapColumns A →
        t.Valid → t.zero = topology.zero → likelihood π A t ≤ M := by
  constructor
  · intro h A t hA _ ht heq
    exact h A t hA ht heq
  · intro h A t hA ht heq
    have hfit : Fits (trim A) data := by
      intro i
      exact (trim_preserves_rows A i).trans (hA i)
    have hb := h (trim A) t hfit (trim_has_no_allgap A) ht heq
    simpa only [trim_preserves_likelihood] using hb

/-- Frequencies may be jointly estimated in any common admissible family. -/
theorem profiled_bounds_iff (frequencies : Set (Stationary σ)) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (data : τ → List σ) (t u : Tree τ) (ht : Covers t) (hu : Covers u) (M : ℝ) :
    (∀ π ∈ frequencies, IsLikelihoodBound π data t M) ↔
      (∀ π ∈ frequencies, IsLikelihoodBound π data u M) := by
  constructor <;> intro h π hπ
  · exact (topology_bounds_iff π alphabet hn ha data t u ht hu M).mp (h π hπ)
  · exact (topology_bounds_iff π alphabet hn ha data t u ht hu M).mpr (h π hπ)

/-- Finite mixtures also satisfy the column bound. The component trees need not even
share a topology, only the same stationary distribution and observed taxa. -/
theorem finite_mixture_bound (π : Stationary σ) (c : τ → Option σ)
    (m : Mix (Tree τ)) (hm : m.Valid)
    (hs : m.All (fun t => t.Valid ∧ Covers t)) (u : Tree τ) (hu : Covers u) :
    m.mean (siteLikelihood π c) ≤ splitBound π c u := by
  apply Mix.mean_le hm
  apply Mix.all_mono hs
  intro t ht
  have h := site_split_bound π c t ht.1
  simpa [splitBound, seen_eq_of_covers c t u ht.2 hu] using h

/-- The same bound in the usual finite-weight representation. -/
theorem finite_weighted_mixture_bound {ι : Type} [Fintype ι]
    (π : Stationary σ) (c : τ → Option σ) (weights : ι → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hws : ∑ i, weights i = 1)
    (trees : ι → Tree τ) (hv : ∀ i, (trees i).Valid) (hc : ∀ i, Covers (trees i))
    (u : Tree τ) (hu : Covers u) :
    (∑ i, weights i * siteLikelihood π c (trees i)) ≤ splitBound π c u := by
  calc
    _ ≤ ∑ i, weights i * splitBound π c u := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have h := site_split_bound π c (trees i) (hv i)
      simpa [splitBound, seen_eq_of_covers c (trees i) u (hc i) hu] using h
    _ = (∑ i, weights i) * splitBound π c u := (Finset.sum_mul _ _ _).symm
    _ = splitBound π c u := by rw [hws, one_mul]

/-- Equal-input kernels are stochastic. -/
theorem transition_sum (π : Stationary σ) (p : ℝ) (a : σ) :
    ∑ b, transition π p a b = 1 := by
  simp [transition, Finset.sum_add_distrib, ← Finset.mul_sum, π.total]

theorem transition_nonneg (π : Stationary σ) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (a b : σ) : 0 ≤ transition π p a b := by
  unfold transition
  exact add_nonneg (mul_nonneg hp (by split_ifs <;> norm_num))
    (mul_nonneg (sub_nonneg.mpr hp1) (π.nonneg b))

theorem transition_reversible (π : Stationary σ) (p : ℝ) (a b : σ) :
    π.prob a * transition π p a b = π.prob b * transition π p b a := by
  by_cases h : a = b
  · subst b; rfl
  · simp [transition, h, Ne.symm h]; ring
end F81Alignment
