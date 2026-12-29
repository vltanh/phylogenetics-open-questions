module

public import LogDetBound.Routes

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] in
theorem average_strict (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ)
    (hi : Integrable g μ) (hp : ∀ ω, 0 < g ω) : 0 < ∫ ω, g ω ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le) hi,
    Function.support_eq_univ (fun ω => (hp ω).ne'), measure_univ]
  exact one_pos

omit [DecidableEq ι] in
theorem average_bilinear (μ : Measure Ω) (F : Ω → Mat ι)
    (h : ∀ i j, Integrable (fun ω => F ω i j) μ) (x y : ι → ℝ) :
    Integrable (fun ω => bilinear (F ω) x y) μ ∧
    bilinear (average μ F) x y = ∫ ω, bilinear (F ω) x y ∂μ := by
  have hi (i : ι) : Integrable (fun ω => ∑ j, F ω i j * y j) μ :=
    integrable_finsetSum _ (fun j _ => (h i j).mul_const (y j))
  constructor
  · exact integrable_finsetSum _ (fun i _ => (hi i).const_mul (x i))
  · simp only [bilinear, dotProduct, mulVec, average, Matrix.of_apply]
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (x i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => (h i j).mul_const (y j))]
    simp only [integral_mul_const]

theorem average_marginal (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f) :
    (∀ i j, Integrable (fun ω => diagonal (f ω).rate.π i j) μ) ∧
    average μ (fun ω => diagonal (f ω).rate.π) = diagonal (marginal μ f) := by
  constructor
  · intro i j
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq] using h.one i
    · simp [Matrix.diagonal_apply_ne _ hij]
  · ext i j
    by_cases hij : i = j
    · subst j
      simp [average, marginal]
    · simp [average, Matrix.diagonal_apply_ne _ hij]

theorem positive_marginal (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) (i : ι) : 0 < marginal μ f i :=
  average_strict μ _ (h.one i) (fun ω => (f ω).rate.positive i)

theorem average_block (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f)
    (x y : ι → ℝ) :
    Integrable (fun ω =>
      blockForm (sisterSite (f ω)) (crossSite (f ω)) (diagonal (f ω).rate.π) x y) μ ∧
    blockForm (sisters μ f) (outgroup μ f) (diagonal (marginal μ f)) x y =
      ∫ ω, blockForm (sisterSite (f ω)) (crossSite (f ω)) (diagonal (f ω).rate.π) x y ∂μ := by
  obtain ⟨ha,ea⟩ := average_bilinear μ (fun ω => sisterSite (f ω)) h.sister x x
  obtain ⟨hb,eb⟩ := average_bilinear μ (fun ω => crossSite (f ω)) h.cross x y
  obtain ⟨hd,ed⟩ := average_bilinear μ (fun ω => diagonal (f ω).rate.π)
    (average_marginal μ f h).1 y y
  rw [(average_marginal μ f h).2] at ed
  have hab : Integrable (fun ω => bilinear (sisterSite (f ω)) x x +
      2 * bilinear (crossSite (f ω)) x y) μ := ha.add (hb.const_mul 2)
  refine ⟨hab.add hd,?_⟩
  unfold blockForm sisters outgroup
  rw [integral_add hab hd, integral_add ha (hb.const_mul 2),
    integral_const_mul, ea, eb, ed]

theorem average_symmetry (μ : Measure Ω) (f : Ω → Draw ι) :
    (sisters μ f)ᵀ = sisters μ f ∧ (outgroup μ f)ᵀ = outgroup μ f := by
  constructor
  · ext i j
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω =>
      congrArg (fun M => M i j) (conditional_symmetry (f ω)).1
  · ext i j
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω =>
      congrArg (fun M => M i j) (conditional_symmetry (f ω)).2

theorem network_ceiling (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f)
    (x : ι → ℝ) :
    bilinear (sisters μ f) x x ≤ bilinear (diagonal (marginal μ f)) x x := by
  obtain ⟨ha,ea⟩ := average_bilinear μ (fun ω => sisterSite (f ω)) h.sister x x
  obtain ⟨hd,ed⟩ := average_bilinear μ (fun ω => diagonal (f ω).rate.π)
    (average_marginal μ f h).1 x x
  rw [(average_marginal μ f h).2] at ed
  rw [sisters, ea, ed]
  exact integral_mono ha hd (fun ω => sister_ceiling (f ω) x)

theorem network_cross_strict (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < bilinear (outgroup μ f) x x := by
  obtain ⟨hb,eb⟩ := average_bilinear μ (fun ω => crossSite (f ω)) h.cross x x
  rw [outgroup, eb]
  exact average_strict μ _ hb (fun ω => cross_strict (f ω) x hx)

theorem network_entry_pos (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) (i j : ι) : 0 < sisters μ f i j :=
  average_strict μ _ (h.sister i j) (fun ω => sister_entry_pos (f ω) i j)

theorem network_block_nonneg (μ : Measure Ω) (f : Ω → Draw ι) (h : SiteIntegrable μ f)
    (x y : ι → ℝ) :
    0 ≤ blockForm (sisters μ f) (outgroup μ f) (diagonal (marginal μ f)) x y := by
  rw [(average_block μ f h x y).2]
  exact integral_nonneg (fun ω => conditional_block_nonneg (f ω) x y)

theorem network_block_strict (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Draw ι)
    (h : SiteIntegrable μ f) (x y : ι → ℝ) (hz : x + y ≠ 0) :
    0 < blockForm (sisters μ f) (outgroup μ f) (diagonal (marginal μ f)) x y := by
  rw [(average_block μ f h x y).2]
  exact average_strict μ _ (average_block μ f h x y).1
    (fun ω => conditional_block_strict (f ω) x y hz)

end

end LogDetBound
