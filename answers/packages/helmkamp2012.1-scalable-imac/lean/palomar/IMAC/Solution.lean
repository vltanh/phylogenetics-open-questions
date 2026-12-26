module
public import IMAC.Main

@[expose] public section

namespace IMACChallenge
open IMAC MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem pairTimes_length (g : Gene) :
    (pairTimes g).length = redCount g * blueCount g := by
  apply IMAC.pairTimes_length <;> assumption

theorem compressed_sum (g : Gene) : massSum g = (pairTimes g).sum := by
  apply IMAC.compressed_sum <;> assumption

theorem linear_event_count (g : Gene) :
    mergeCount g + 1 = redCount g + blueCount g := by
  apply IMAC.linear_event_count <;> assumption

theorem tagged_first_exact (k : ℕ) : taggedFirst k = 1 := by
  apply IMAC.tagged_first_exact <;> assumption

theorem tagged_second_exact (k : ℕ) : taggedSecond k = 2 := by
  apply IMAC.tagged_second_exact <;> assumption

theorem tagged_shared_exact (k : ℕ) : taggedShared k = 4/3 := by
  apply IMAC.tagged_shared_exact <;> assumption

theorem tagged_disjoint_exact (k : ℕ) : taggedDisjoint k = 11/9 := by
  apply IMAC.tagged_disjoint_exact <;> assumption

theorem shared_moment_formula (x : ℝ) : sharedMoment x = 2-2*x/3 := by
  apply IMAC.shared_moment_formula <;> assumption

theorem disjoint_moment_formula (x : ℝ) :
    disjointMoment x = 2-4*x/3+5*x^2/9 := by
  apply IMAC.disjoint_moment_formula <;> assumption

theorem pair_kernel_sum (a b : ℕ) (x : ℝ) :
    (∑ i : Fin (a+1) × Fin (b+1),
      ∑ j : Fin (a+1) × Fin (b+1), pairKernel x i j) =
      (((a : ℝ)+1)*((b : ℝ)+1))*momentNumerator a b x := by
  apply IMAC.pair_kernel_sum <;> assumption

theorem locus_expectation_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : ℕ) (x : ℝ)
    (X : (Fin (a+1) × Fin (b+1)) → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hpair : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = pairKernel x i j) :
    (∫ ω, ((∑ i, X i ω) / (((a : ℝ)+1)*((b : ℝ)+1)))^2 ∂μ) =
      locusSecond a b x := by
  apply IMAC.locus_expectation_bridge <;> assumption

theorem locus_second_le_two (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    locusSecond a b x ≤ 2 := by
  apply IMAC.locus_second_le_two <;> assumption

theorem zero_divergence_variance (a b : ℕ) :
    locusSecond a b 1 - 1 =
      2/9 + (((a : ℝ)+(b : ℝ))/9+7/9) /
        (((a : ℝ)+1)*((b : ℝ)+1)) := by
  apply IMAC.zero_divergence_variance <;> assumption

theorem minimum_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y Z : Ω → ℝ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hdom : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ Y ω)
    (hm : (∫ ω, Y ω^2 ∂μ) ≤ 2) :
    (∫ ω, Z ω^2 ∂μ) ≤ 2 := by
  exact IMAC.minimum_second_moment μ Y Z hY hZ hdom hm

theorem block_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (hr : 0 < r)
    (X : Fin r → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hm : ∀ i, (∫ ω, X i ω^2 ∂μ) ≤ 2) :
    variance (average r X) μ ≤ 2/(r : ℝ) := by
  apply IMAC.block_variance <;> assumption

theorem block_failure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (hr : 0 < r)
    (X : Fin r → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hm : ∀ i, (∫ ω, X i ω^2 ∂μ) ≤ 2)
    (b ε : ℝ) (hmean : ∀ i, (∫ ω, X i ω ∂μ) = b)
    (hε : 0 < ε) (hbudget : 16 ≤ (r : ℝ)*ε^2) :
    μ {ω | ε ≤ |average r X ω-b|} ≤ ENNReal.ofReal (1/8 : ℝ) := by
  apply IMAC.block_failure <;> assumption

theorem independent_bad_block_tail (q : ℕ) (ps : List ℝ)
    (hlen : ps.length = 2*q+1)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1/8) :
    bernTail (q+1) ps ≤ (1/2 : ℝ)^(q+1) := by
  apply IMAC.independent_bad_block_tail <;> assumption

theorem median_bad_count (q : ℕ) (y : Fin (2*q+1) → ℝ) (m b ε : ℝ)
    (hmedian : IsMedian q y m) (hbad : ε < |m-b|) :
    q+1 ≤ (Finset.univ.filter (fun i => ε < |y i-b|)).card := by
  apply IMAC.median_bad_count <;> assumption

theorem finite_coupling_bound {Ω : Type*} [Fintype Ω] (p f g : Ω → ℝ)
    (bad : Ω → Prop) [DecidablePred bad]
    (hp : ∀ ω, 0 ≤ p ω)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1)
    (heq : ∀ ω, ¬bad ω → f ω=g ω) :
    |∑ ω, p ω*(f ω-g ω)| ≤ ∑ ω, if bad ω then p ω else 0 := by
  apply IMAC.finite_coupling_bound <;> assumption

theorem jump_mixture_bound {Ω : Type*} [Fintype Ω] (p rate : Ω → ℝ)
    (R h : ℝ) (hp : ∀ ω, 0 ≤ p ω) (hnorm : ∑ ω, p ω=1)
    (hrate : ∀ ω, rate ω ≤ R) (hh : 0 ≤ h) :
    (∑ ω, p ω*(1-Real.exp (-rate ω*h))) ≤ R*h := by
  apply IMAC.jump_mixture_bound <;> assumption

theorem inverse_root_range {d t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hb1 : b ≤ 1) (heq : t+b=d) : max 0 (d-1) ≤ t ∧ t ≤ d := by
  apply IMAC.inverse_root_range <;> assumption

theorem residual_transfer {t b bHat d ε ρ : ℝ}
    (hb : |bHat-b| ≤ ε) (hr : |t+bHat-d| ≤ ρ) :
    |t+b-d| ≤ ρ+ε := by
  apply IMAC.residual_transfer <;> assumption

theorem grid_root_cover (f fHat : ℝ → ℝ) {t g d ε K h : ℝ}
    (hroot : f t=d) (happrox : |fHat g-f g| ≤ ε)
    (hlip : |f g-f t| ≤ K*|g-t|) (hK : 0 ≤ K)
    (hgrid : |g-t| ≤ h) : |fHat g-d| ≤ ε+K*h := by
  apply IMAC.grid_root_cover <;> assumption

theorem exclude_grid_point (f fHat : ℝ → ℝ) {g d ε : ℝ}
    (happrox : |fHat g-f g| ≤ ε) (hbad : ε < |fHat g-d|) : f g ≠ d := by
  apply IMAC.exclude_grid_point <;> assumption

theorem locus_variance_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℕ) (x : ℝ)
    (X : (Fin (a+1) × Fin (b+1)) → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 1)
    (hpair : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = pairKernel x i j) :
    variance (fun ω => (∑ i, X i ω) / (((a : ℝ)+1)*((b : ℝ)+1))) μ =
      locusSecond a b x - 1 := by
  apply IMAC.locus_variance_bridge <;> assumption

end IMACChallenge
