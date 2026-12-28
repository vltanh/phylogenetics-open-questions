import NonreversibleLogdet.Kernel
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open scoped BigOperators
open Matrix MeasureTheory

noncomputable section

namespace NonreversibleLogdet

variable {n Ω : Type*} [Fintype n] [DecidableEq n]
variable [MeasurableSpace Ω] (μ : Measure Ω)

/-- Entrywise expectation. It covers continuous as well as discrete mixing laws. -/
def expected (F : Ω → Matrix n n ℝ) : Matrix n n ℝ := fun i j => ∫ ω, F ω i j ∂μ

/-- Explicit integrability hypothesis, automatically satisfied for measurable
probability matrices under a finite measure. -/
def EntriesIntegrable (F : Ω → Matrix n n ℝ) : Prop :=
  ∀ i j, Integrable (fun ω => F ω i j) μ

lemma integrable_quadratic (F : Ω → Matrix n n ℝ) (hF : EntriesIntegrable μ F)
    (x : n → ℝ) : Integrable (fun ω => x ⬝ᵥ (F ω *ᵥ x)) μ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hF i j).mul_const (x j)).const_mul (x i)

lemma expected_quadratic (F : Ω → Matrix n n ℝ) (hF : EntriesIntegrable μ F)
    (x : n → ℝ) :
    x ⬝ᵥ (expected μ F *ᵥ x) = ∫ ω, x ⬝ᵥ (F ω *ᵥ x) ∂μ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, expected]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    ((hF i j).mul_const (x j)).const_mul (x i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => ((hF i j).mul_const (x j)).const_mul (x i))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [integral_const_mul, integral_mul_const]

lemma expected_hermitian (F : Ω → Matrix n n ℝ) (hF : ∀ ω, (F ω).IsHermitian) :
    (expected μ F).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [expected, star_trivial]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by simpa using (hF ω).apply i j

/-- Continuous mixtures preserve positive semidefiniteness. -/
theorem expected_posSemidef (F : Ω → Matrix n n ℝ)
    (hF : EntriesIntegrable μ F) (hpos : ∀ ω, (F ω).PosSemidef) :
    (expected μ F).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (expected_hermitian μ F (fun ω => (hpos ω).isHermitian)) ?_
  intro x
  simp only [star_trivial]
  rw [expected_quadratic μ F hF x]
  exact integral_nonneg fun ω => by simpa using (hpos ω).dotProduct_mulVec_nonneg x

/-- A nonzero mixture of positive definite kernels remains positive definite. -/
theorem expected_posDef (F : Ω → Matrix n n ℝ)
    (hμ : μ Set.univ ≠ 0) (hF : EntriesIntegrable μ F)
    (hpos : ∀ ω, (F ω).PosDef) : (expected μ F).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (expected_hermitian μ F (fun ω => (hpos ω).isHermitian)) ?_
  intro x hx
  simp only [star_trivial]
  rw [expected_quadratic μ F hF x]
  have hp : ∀ ω, 0 < x ⬝ᵥ (F ω *ᵥ x) := fun ω => by
    simpa using (hpos ω).dotProduct_mulVec_pos hx
  apply (integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le)
    (integrable_quadratic μ F hF x)).2
  have hs : Function.support (fun ω => x ⬝ᵥ (F ω *ᵥ x)) = Set.univ := by
    ext ω
    simp [Function.mem_support, (hp ω).ne']
  rw [hs]
  exact pos_iff_ne_zero.mpr hμ

lemma entriesIntegrable_sub (F G : Ω → Matrix n n ℝ)
    (hF : EntriesIntegrable μ F) (hG : EntriesIntegrable μ G) :
    EntriesIntegrable μ (fun ω => F ω - G ω) := fun i j => (hF i j).sub (hG i j)

lemma expected_sub (F G : Ω → Matrix n n ℝ)
    (hF : EntriesIntegrable μ F) (hG : EntriesIntegrable μ G) :
    expected μ (fun ω => F ω - G ω) = expected μ F - expected μ G := by
  ext i j
  exact integral_sub (hF i j) (hG i j)

/-- A strict contrast on any positive-probability event survives arbitrary mixing. -/
theorem expected_ne_of_strict_contrast (F G : Ω → Matrix n n ℝ)
    (hF : EntriesIntegrable μ F) (hG : EntriesIntegrable μ G)
    (horder : ∀ ω, (F ω - G ω).PosSemidef)
    (x : n → ℝ) (S : Set Ω) (hS : 0 < μ S)
    (hstrict : ∀ ω ∈ S, 0 < x ⬝ᵥ ((F ω - G ω) *ᵥ x)) :
    expected μ F ≠ expected μ G := by
  have hI := entriesIntegrable_sub μ F G hF hG
  have hn : ∀ ω, 0 ≤ x ⬝ᵥ ((F ω - G ω) *ᵥ x) := fun ω => by
    simpa using (horder ω).dotProduct_mulVec_nonneg x
  have hp : 0 < ∫ ω, x ⬝ᵥ ((F ω - G ω) *ᵥ x) ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hn
      (integrable_quadratic μ _ hI x)).2
    apply lt_of_lt_of_le hS
    exact measure_mono fun ω hω => (hstrict ω hω).ne'
  rw [← expected_quadratic μ _ hI x, expected_sub μ F G hF hG] at hp
  intro heq
  rw [heq, sub_self, Matrix.zero_mulVec, dotProduct_zero] at hp
  exact (lt_irrefl 0) hp

end NonreversibleLogdet
