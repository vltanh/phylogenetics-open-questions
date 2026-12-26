import BookPCA.Quadratic

noncomputable section
open scoped BigOperators
open Polynomial
namespace BookPCA

-- BEGIN POLYNOMIAL DEFINITIONS
def polyA (M : Moments) : Polynomial ℝ := Polynomial.C M.a0 + Polynomial.C M.a2 * X ^ 2
def polyB (M : Moments) : Polynomial ℝ := Polynomial.C M.b0 + Polynomial.C M.b1 * X + Polynomial.C M.b2 * X ^ 2
def polyC (M : Moments) : Polynomial ℝ := Polynomial.C M.c0 + Polynomial.C M.c1 * X + Polynomial.C M.c2 * X ^ 2
def polyDenom : Polynomial ℝ := 1 + X ^ 2

def polyLine {I K : Type*} (D : Sample I K) (t : I × Bool) : Polynomial ℝ :=
  Polynomial.C (D.x t.1) + Polynomial.C (if t.2 then D.y t.1 else -D.y t.1) * X

def branchNumerator {I K : Type*} (D : Sample I K) (M : Moments) : Branch I → Polynomial ℝ
  | .stationary => polyA M * polyC M - polyB M ^ 2
  | .boundary t => polyA M * polyLine D t ^ 2 - 2 * polyB M * polyLine D t + polyC M

def branchDenominator {I : Type*} (M : Moments) : Branch I → Polynomial ℝ
  | .stationary => polyA M * polyDenom
  | .boundary _ => polyDenom

def lowerPolynomial {I K : Type*} (D : Sample I K) (M : Moments) (br : Branch I) (t : I × Bool) : Polynomial ℝ :=
  match br with
  | .stationary => polyB M - polyA M * polyLine D t
  | .boundary u => polyLine D u - polyLine D t

def upperPolynomial {I K : Type*} (D : Sample I K) (M : Moments) (br : Branch I) (t : I × Bool) : Polynomial ℝ :=
  match br with
  | .stationary => polyA M * polyLine D t - polyB M
  | .boundary u => polyLine D t - polyLine D u

noncomputable def branchGuards {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (g : I → Side) (br : Branch I) : Finset (Polynomial ℝ) := by
  classical
  exact (lowerTags D j k g).image (lowerPolynomial D (moments D g) br) ∪
    (upperTags D j k g).image (upperPolynomial D (moments D g) br)

structure RationalProblem where
  numerator : Polynomial ℝ
  denominator : Polynomial ℝ
  guards : Finset (Polynomial ℝ)

def RationalProblem.value (P : RationalProblem) (s : ℝ) := P.numerator.eval s / P.denominator.eval s

def RationalProblem.Feasible (P : RationalProblem) (s : ℝ) : Prop :=
  0 < s ∧ ∀ p ∈ P.guards, 0 ≤ p.eval s

def RationalProblem.stationary (P : RationalProblem) : Polynomial ℝ :=
  P.numerator.derivative * P.denominator - P.numerator * P.denominator.derivative

def branchProblem {I K : Type*} [Fintype I] [DecidableEq K]
    (D : Sample I K) (j k : K) (g : I → Side) (br : Branch I) : RationalProblem :=
  ⟨branchNumerator D (moments D g) br, branchDenominator (moments D g) br,
    branchGuards D j k g br⟩
-- END POLYNOMIAL DEFINITIONS

@[simp] theorem polyA_eval (M : Moments) (s : ℝ) : (polyA M).eval s = A M s := by simp [polyA, A]
@[simp] theorem polyB_eval (M : Moments) (s : ℝ) : (polyB M).eval s = B M s := by simp [polyB, B]
@[simp] theorem polyC_eval (M : Moments) (s : ℝ) : (polyC M).eval s = C M s := by simp [polyC, C]
@[simp] theorem polyDenom_eval (s : ℝ) : polyDenom.eval s = denom s := by simp [polyDenom, denom]
@[simp] theorem polyLine_eval {I K : Type*} (D : Sample I K) (t : I × Bool) (s : ℝ) :
    (polyLine D t).eval s = lineValue D t s := by simp [polyLine, lineValue]

theorem branch_value {I K : Type*} (D : Sample I K) (M : Moments) (br : Branch I) (s : ℝ)
    (ha : A M s ≠ 0) :
    (branchNumerator D M br).eval s / (branchDenominator M br).eval s =
      quadratic M (branchIntercept D M br s) s := by
  have hd := ne_of_gt (denom_pos s)
  cases br with
  | stationary =>
    simp only [branchNumerator, branchDenominator, branchIntercept,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, polyA_eval, polyB_eval, polyC_eval, polyDenom_eval]
    unfold quadratic
    field_simp
    <;> ring
  | boundary t => simp [branchNumerator, branchDenominator, branchIntercept, quadratic]

variable {I K : Type*} [Fintype I] [DecidableEq K]

theorem branch_denominator_positive (D : Sample I K) (g : I → Side) (br : Branch I)
    (hw : ∀ i, 0 ≤ D.weight i) (hW : 0 < ∑ i, D.weight i) (s : ℝ) (hs : 0 < s) :
    0 < (branchDenominator (moments D g) br).eval s := by
  cases br <;> simp only [branchDenominator, Polynomial.eval_mul, polyA_eval, polyDenom_eval]
  · exact mul_pos (A_positive D g hw hW s hs) (denom_pos s)
  · exact denom_pos s

/-- The polynomial guards are exactly the metric regime inequalities. -/
theorem branch_feasible (D : Sample I K) (j k : K) (g : I → Side) (br : Branch I)
    (hw : ∀ i, 0 ≤ D.weight i) (hW : 0 < ∑ i, D.weight i) (s : ℝ) (hs : 0 < s)
    (hp : PageCompatible D j k g) :
    (branchProblem D j k g br).Feasible s ↔
      ValidRegime D j k g (branchIntercept D (moments D g) br s) s := by
  classical
  have ha := A_positive D g hw hW s hs
  have hlo (t : I × Bool) :
      0 ≤ (lowerPolynomial D (moments D g) br t).eval s ↔
      lineValue D t s ≤ branchIntercept D (moments D g) br s := by
    cases br <;> simp only [lowerPolynomial, branchIntercept, Polynomial.eval_sub,
      Polynomial.eval_mul, polyA_eval, polyB_eval, polyLine_eval]
    · rw [sub_nonneg, le_div_iff₀ ha]
      constructor <;> intro h <;> nlinarith
    · exact sub_nonneg
  have hup (t : I × Bool) :
      0 ≤ (upperPolynomial D (moments D g) br t).eval s ↔
      branchIntercept D (moments D g) br s ≤ lineValue D t s := by
    cases br <;> simp only [upperPolynomial, branchIntercept, Polynomial.eval_sub,
      Polynomial.eval_mul, polyA_eval, polyB_eval, polyLine_eval]
    · rw [sub_nonneg, div_le_iff₀ ha]
      constructor <;> intro h <;> nlinarith
    · exact sub_nonneg
  rw [regime_interval]
  constructor
  · rintro ⟨_, hg⟩
    refine ⟨hp, ?_, ?_⟩
    · intro t ht
      exact (hlo t).mp (hg _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)))
    · intro t ht
      exact (hup t).mp (hg _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)))
  · rintro ⟨_, hl, hu⟩
    refine ⟨hs, ?_⟩
    intro p hmem
    change p ∈ branchGuards D j k g br at hmem
    rcases Finset.mem_union.mp hmem with hl' | hu'
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl'
      exact (hlo t).mpr (hl t ht)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu'
      exact (hup t).mpr (hu t ht)

theorem branch_metric_value (D : Sample I K) (j k : K) (g : I → Side) (br : Branch I)
    (hD : Nonnegative D) (hW : 0 < ∑ i, D.weight i) (s : ℝ) (hs : 0 < s)
    (hg : ValidRegime D j k g (branchIntercept D (moments D g) br s) s) :
    (branchProblem D j k g br).value s =
      crossingLoss D j k (branchIntercept D (moments D g) br s) s := by
  rw [regime_quadratic D j k _ s g hD.1 (le_of_lt hs) hg]
  exact branch_value D (moments D g) br s (ne_of_gt (A_positive D g hD.2 hW s hs))

/-- Numerators have degree at most four and guards degree at most three. -/
theorem branch_degrees (D : Sample I K) (M : Moments) (br : Branch I) (t : I × Bool) :
    (branchNumerator D M br).natDegree ≤ 4 ∧
    (branchDenominator M br).natDegree ≤ 4 ∧
    (lowerPolynomial D M br t).natDegree ≤ 3 ∧
    (upperPolynomial D M br t).natDegree ≤ 3 := by
  cases br <;> simp only [branchNumerator, branchDenominator, lowerPolynomial, upperPolynomial,
    polyA, polyB, polyC, polyDenom, polyLine]
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩ <;> compute_degree!

theorem boundary_stationary_degree (D : Sample I K) (M : Moments) (t : I × Bool) :
    ((branchNumerator D M (.boundary t)).derivative * branchDenominator M (.boundary t) -
      branchNumerator D M (.boundary t) * (branchDenominator M (.boundary t)).derivative).natDegree ≤ 5 := by
  let N := branchNumerator D M (.boundary t)
  let Dp := branchDenominator M (.boundary t)
  have hn : N.natDegree ≤ 4 := (branch_degrees D M (.boundary t) t).1
  have hd : Dp.natDegree ≤ 2 := by
    change (1 + (X : Polynomial ℝ)^2).natDegree ≤ 2
    compute_degree!
  have hnd := Polynomial.natDegree_derivative_le N
  have hdd := Polynomial.natDegree_derivative_le Dp
  change (N.derivative * Dp - N * Dp.derivative).natDegree ≤ 5
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_mul_le).trans (by omega)
  · exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- The degree-seven leading terms cancel in the stationary-intercept branch. -/
theorem stationary_degree (D : Sample I K) (M : Moments) (br : Branch I) :
    ((branchNumerator D M br).derivative * branchDenominator M br -
      branchNumerator D M br * (branchDenominator M br).derivative).natDegree ≤ 6 := by
  cases br with
  | stationary =>
    let n0 := M.a0 * M.c0 - M.b0 ^ 2
    let n1 := M.a0 * M.c1 - 2 * M.b0 * M.b1
    let n2 := M.a0 * M.c2 + M.a2 * M.c0 - M.b1 ^ 2 - 2 * M.b0 * M.b2
    let n3 := M.a2 * M.c1 - 2 * M.b1 * M.b2
    let n4 := M.a2 * M.c2 - M.b2 ^ 2
    let d0 := M.a0
    let d2 := M.a0 + M.a2
    let d4 := M.a2
    have he : (branchNumerator D M (.stationary : Branch I)).derivative * branchDenominator M (.stationary : Branch I) -
        branchNumerator D M .stationary * (branchDenominator M (.stationary : Branch I)).derivative =
        Polynomial.C (n1 * d0) + Polynomial.C (2*n2*d0 - 2*n0*d2)*X +
        Polynomial.C (3*n3*d0 - n1*d2)*X^2 + Polynomial.C (4*n4*d0 - 4*n0*d4)*X^3 +
        Polynomial.C (n3*d2 - 3*n1*d4)*X^4 + Polynomial.C (2*n4*d2 - 2*n2*d4)*X^5 -
        Polynomial.C (n3*d4)*X^6 := by
      dsimp [branchNumerator, branchDenominator, polyA, polyB, polyC, polyDenom, n0,n1,n2,n3,n4,d0,d2,d4]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_C, Polynomial.derivative_X,
        Polynomial.derivative_one, Nat.cast_ofNat]
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_pow, map_ofNat]
      ring
    rw [he]
    compute_degree!
  | boundary t => exact (boundary_stationary_degree D M t).trans (by norm_num)

end BookPCA
end
