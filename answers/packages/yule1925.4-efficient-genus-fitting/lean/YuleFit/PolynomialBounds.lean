module
public import YuleFit.PolynomialMoments
public import YuleFit.TensorEnvelopes
@[expose] public noncomputable section
namespace YuleFit
open MeasureTheory

lemma polynomial_product_bound (k r s : ℕ) (x y C D : ℝ) (hC : 0 ≤ C)
    (bx : ‖x‖ ≤ C*(k+1:ℝ)^r) (byy : ‖y‖ ≤ D*(k+1:ℝ)^s) :
    ‖x*y‖ ≤ (C*D)*(k+1:ℝ)^(r+s) := by
  rw [norm_mul]
  calc
    _ ≤ (C*(k+1:ℝ)^r)*(D*(k+1:ℝ)^s) := mul_le_mul bx byy (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma polynomial_add_bound (k r : ℕ) (x y C D : ℝ)
    (bx : ‖x‖ ≤ C*(k+1:ℝ)^r) (byy : ‖y‖ ≤ D*(k+1:ℝ)^r) :
    ‖x+y‖ ≤ (C+D)*(k+1:ℝ)^r := by
  calc
    _ ≤ ‖x‖+‖y‖ := norm_add_le _ _
    _ ≤ C*(k+1:ℝ)^r+D*(k+1:ℝ)^r := add_le_add bx byy
    _ = _ := by ring

lemma genus_polynomial_summable (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (g : ℕ → ℝ) (C : ℝ) (r : ℕ) (bound : ∀ k, ‖g k‖ ≤ C*(k+1:ℝ)^r) :
    Summable (fun k => prob a θ k*‖g k‖) := by
  apply Summable.of_norm_bounded ((probability_polynomial_moment_summable a θ ha hb hθ r).mul_left C)
  intro k
  rw [norm_mul,norm_norm,Real.norm_of_nonneg (prob_positive_core a θ ha hb hθ k).le]
  calc
    _ ≤ prob a θ k*(C*(k+1:ℝ)^r) := mul_le_mul_of_nonneg_left (bound k) (prob_positive_core a θ ha hb hθ k).le
    _ = _ := by ring

lemma genus_integrable_polynomial (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (g : ℕ → ℝ) (C : ℝ) (r : ℕ) (bound : ∀ k, ‖g k‖ ≤ C*(k+1:ℝ)^r) :
    Integrable g (genusPMF a θ ha hb hθ).toMeasure :=
  genus_integrable_of_summable a θ ha hb hθ g (genus_polynomial_summable a θ ha hb hθ g C r bound)

lemma polynomial_bound_memLp (a θ : ℝ) (ha : 0 < a) (hb : a < 1) (hθ : 0 < θ)
    (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (r : ℕ) (bound : ∀ k, ‖g k‖ ≤ C*(k+1:ℝ)^r) :
    MemLp g 2 (genusPMF a θ ha hb hθ).toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  apply genus_integrable_polynomial a θ ha hb hθ _ (C*C) (r+r)
  intro k
  simpa only [pow_two] using polynomial_product_bound k r r (g k) (g k) C C hC (bound k) (bound k)

end YuleFit
