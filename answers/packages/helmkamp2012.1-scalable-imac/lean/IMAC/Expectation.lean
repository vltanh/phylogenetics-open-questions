module
public import IMAC.Moments

@[expose] public section
namespace IMAC
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Analytic bridge from the pair-product table to the actual random locus mean.
The joint-moment hypotheses are explicit; the sampler's continuous-time law is
not silently identified with the algebraic table. -/
theorem locus_expectation_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (a b : ℕ) (x : ℝ)
    (X : (Fin (a+1) × Fin (b+1)) → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hpair : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = pairKernel x i j) :
    (∫ ω, ((∑ i, X i ω) / (((a : ℝ)+1)*((b : ℝ)+1)))^2 ∂μ) =
      locusSecond a b x := by
  let d : ℝ := ((a : ℝ)+1)*((b : ℝ)+1)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have he : (fun ω => ((∑ i, X i ω) / d)^2) =
      (fun ω => (∑ i, ∑ j, X i ω * X j ω) / d^2) := by
    funext ω
    rw [div_pow]
    congr 1
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hs : (∫ ω, (∑ i, ∑ j, X i ω * X j ω) ∂μ) =
      ∑ i : Fin (a+1) × Fin (b+1),
        ∑ j : Fin (a+1) × Fin (b+1), pairKernel x i j := by
    rw [integral_finsetSum Finset.univ (f := fun i ω => ∑ j, X i ω * X j ω)
      (fun i _ => integrable_finsetSum Finset.univ (f := fun j ω => X i ω * X j ω)
        (fun j _ => (hX i).integrable_mul (hX j)))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum Finset.univ (f := fun j ω => X i ω * X j ω)
      (fun j _ => (hX i).integrable_mul (hX j))]
    exact Finset.sum_congr rfl (fun j _ => hpair i j)
  change (∫ ω, ((∑ i, X i ω)/d)^2 ∂μ) = _
  rw [he, integral_div, hs, pair_kernel_sum]
  change (d*momentNumerator a b x)/d^2 = momentNumerator a b x/d
  field_simp [hd]
  <;> ring

/-- Actual variance, not just second-moment algebra, under the displayed
pair moments and common first moments. -/
theorem locus_variance_bridge {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a b : ℕ) (x : ℝ)
    (X : (Fin (a+1) × Fin (b+1)) → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∀ i, (∫ ω, X i ω ∂μ) = 1)
    (hpair : ∀ i j, (∫ ω, X i ω * X j ω ∂μ) = pairKernel x i j) :
    variance (fun ω => (∑ i, X i ω) / (((a : ℝ)+1)*((b : ℝ)+1))) μ =
      locusSecond a b x - 1 := by
  let d : ℝ := ((a : ℝ)+1)*((b : ℝ)+1)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hY : MemLp (fun ω => (∑ i, X i ω)/d) 2 μ := by
    simpa only [div_eq_mul_inv] using
      (memLp_finsetSum Finset.univ (fun i _ => hX i)).mul_const d⁻¹
  have hfirst : (∫ ω, (∑ i, X i ω)/d ∂μ) = 1 := by
    rw [integral_div,
      integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp_rw [hmean]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact div_self hd
  change variance (fun ω => (∑ i, X i ω)/d) μ = _
  rw [variance_eq_sub hY]
  change (∫ ω, ((∑ i, X i ω)/d)^2 ∂μ) - (∫ ω, (∑ i, X i ω)/d ∂μ)^2 = _
  rw [hfirst]
  have hsecond := locus_expectation_bridge μ a b x X hX hpair
  change (∫ ω, ((∑ i, X i ω)/d)^2 ∂μ) = locusSecond a b x at hsecond
  rw [hsecond]
  norm_num

/-- Taking a minimum across loci preserves the uniform second-moment bound.
`Z` is the minimum and `Y` any one locus; the statement also applies to every
nonnegative random quantity dominated by one locus. -/
theorem minimum_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y Z : Ω → ℝ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hdom : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ Y ω)
    (hm : (∫ ω, Y ω^2 ∂μ) ≤ 2) :
    (∫ ω, Z ω^2 ∂μ) ≤ 2 := by
  apply (integral_mono hZ.integrable_sq hY.integrable_sq _).trans hm
  intro ω
  rcases hdom ω with ⟨hz, hzy⟩
  have hy : 0 ≤ Y ω := hz.trans hzy
  nlinarith

/-- The variance of a mean of independent replicates with second moment at most
2 is at most `2/r`. Pairwise independence is enough inside one block. -/
theorem block_variance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (hr : 0 < r)
    (X : Fin r → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hm : ∀ i, (∫ ω, X i ω^2 ∂μ) ≤ 2) :
    variance (average r X) μ ≤ 2/(r : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hvar : ∀ i, variance (X i) μ ≤ 2 := by
    intro i
    exact (variance_le_expectation_sq (hX i).aestronglyMeasurable).trans (hm i)
  have hs : variance (fun ω => ∑ i, X i ω) μ = ∑ i, variance (X i) μ := by
    have hpoint : (∑ i, X i) = (fun ω => ∑ i, X i ω) := by
      funext ω
      exact Finset.sum_apply ω _ _
    rw [← hpoint]
    exact IndepFun.variance_sum (s := Finset.univ) (X := X) (μ := μ) (fun i _ => hX i)
      (fun i _ j _ hij => hind hij)
  change variance (fun ω => (∑ i, X i ω) / (r : ℝ)) μ ≤ 2 / (r : ℝ)
  simp only [div_eq_mul_inv]
  rw [variance_mul_const, hs]
  have hsum : (∑ i : Fin r, variance (X i) μ) ≤ (r : ℝ)*2 := by
    calc
      _ ≤ ∑ _i : Fin r, (2 : ℝ) := Finset.sum_le_sum (fun i _ => hvar i)
      _ = _ := by simp
  calc
    _ ≤ ((r : ℝ)*2)*((r : ℝ)⁻¹)^2 :=
      mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
    _ = 2*(r : ℝ)⁻¹ := by field_simp [hr0] <;> ring

/-- One independent block has failure probability at most 1/8 as soon as
`r ε² ≥ 16`. The mean `b` is supplied by equality of actual integrals. -/
theorem block_failure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℕ) (hr : 0 < r)
    (X : Fin r → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (hm : ∀ i, (∫ ω, X i ω^2 ∂μ) ≤ 2)
    (b ε : ℝ) (hmean : ∀ i, (∫ ω, X i ω ∂μ) = b)
    (hε : 0 < ε) (hbudget : 16 ≤ (r : ℝ)*ε^2) :
    μ {ω | ε ≤ |average r X ω-b|} ≤ ENNReal.ofReal (1/8 : ℝ) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have havgLp : MemLp (average r X) 2 μ := by
    change MemLp (fun ω => (∑ i, X i ω) / (r : ℝ)) 2 μ
    simpa only [div_eq_mul_inv] using
      (memLp_finsetSum Finset.univ (fun i _ => hX i)).mul_const ((r : ℝ)⁻¹)
  have havg : (∫ ω, average r X ω ∂μ) = b := by
    rw [show average r X = (fun ω => (∑ i, X i ω)/(r : ℝ)) from rfl,
      integral_div, integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp_rw [hmean]
    simp [hr0]
  have hcheb := meas_ge_le_variance_div_sq havgLp hε
  rw [havg] at hcheb
  apply hcheb.trans
  apply ENNReal.ofReal_le_ofReal
  have hv := block_variance μ r hr X hX hind hm
  apply (div_le_iff₀ (sq_pos_of_pos hε)).2
  have hb : 2/(r : ℝ) ≤ (1/8 : ℝ)*ε^2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < r)).2
    nlinarith
  exact hv.trans hb
end IMAC
