module

public import DiscoErrors.Raw

@[expose] public noncomputable section

namespace DiscoErrors
open Filter MeasureTheory ProbabilityTheory

/-- Any comparisons above the same family-level lower bounds hold
simultaneously, including comparisons chosen after seeing the sample. -/
theorem iidContrasts {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : ι → ℕ → Ω → ℝ)
    (hint : ∀ i, Integrable (X i 0) μ)
    (hind : ∀ i, Pairwise (fun j k => IndepFun (X i j) (X i k) μ))
    (hid : ∀ i j, IdentDistrib (X i j) (X i 0) μ μ)
    (pos : ∀ i, 0 < ∫ ω, X i 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ i, ∀ D : ℕ → ℝ, (∀ j < m, X i j ω ≤ D j) →
        0 < ∑ j ∈ Finset.range m, D j := by
  simp only [Filter.eventually_all]
  intro i
  filter_upwards [strong_law_ae_real (X i) (hint i) (hind i) (hid i)] with ω h
  filter_upwards [h.eventually (lt_mem_nhds (pos i))] with m hm
  intro D hD
  have gt : 0 < ∑ j ∈ Finset.range m, X i j ω :=
    by
      by_contra! n
      exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg n (Nat.cast_nonneg m))) hm
  exact gt.trans_le (Finset.sum_le_sum fun j hj => hD j (Finset.mem_range.mp hj))

/-- A strict quartet margin over every competing resolution implies a strict
score margin over any tree differing on at least one quartet. -/
theorem uniqueScore {ι q : Type*} [Fintype ι] (vote : ι → q → ℝ) (truth alt : ι → q)
    (margin : ∀ i r, r ≠ truth i → vote i r < vote i (truth i)) (diff : alt ≠ truth) :
    (∑ i, vote i (alt i)) < ∑ i, vote i (truth i) := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp diff
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,margin _ _ h⟩
  by_cases e : alt j = truth j
  · rw [e]
  · exact (margin _ _ e).le

/-- A pairwise mean sharing a clean mass p at the ideal distance d
has bias at most R(1-p/M) when mean coverage is at most M. -/
theorem cleanBias (p M R d K S : ℝ) (hp : 0 < p) (hk : p ≤ K) (cap : K ≤ M)
    (hd : 0 ≤ d) (hr : d ≤ R) (lo : p*d ≤ S) (hi : S-p*d ≤ R*(K-p)) :
    |S/K-d| ≤ R*(1-p/M) := by
  have k := hp.trans_le hk
  have mm := k.trans_le cap
  have he : R*(1-p/M) ≥ R*(1-p/K) := by
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_left hp.le k cap) _) (hd.trans hr)
  apply le_trans _ he
  rw [abs_le]
  constructor
  · field_simp
    nlinarith
  · field_simp
    nlinarith

end DiscoErrors
