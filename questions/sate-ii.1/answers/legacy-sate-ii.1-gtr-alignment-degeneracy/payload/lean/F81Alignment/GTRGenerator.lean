module

public import F81Alignment.GTRSemigroup
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open scoped BigOperators NNReal Matrix.Norms.Operator

-- Matrix exponential lemmas transport the operator norm to the canonical
-- product topology. Mathlib uses this elaboration option for the same bridge.
set_option backward.isDefEq.respectTransparency false

namespace GTRAlignment

abbrev RateMatrix := Matrix State State ℝ

/-- Canonical matrix exponential shared by every copied raw probability definition. -/
abbrev matrixTransition (Q : RateMatrix) (t : ℝ) : RateMatrix :=
  NormedSpace.exp (t • Q)

/-- An ordinary stationary reversible continuous-time rate matrix. Zero
off-diagonal rates are allowed, so this includes the strictly positive GTR model. -/
structure Generator where
  freq : Frequencies
  rate : RateMatrix
  offdiag : ∀ a b, a ≠ b → 0 ≤ rate a b
  row_sum : ∀ a, ∑ b, rate a b = 0
  reversible : ∀ a b, freq.prob a * rate a b = freq.prob b * rate b a

theorem matrix_pow_nonneg (A : RateMatrix) (hA : ∀ a b, 0 ≤ A a b)
    (n : ℕ) : ∀ a b, 0 ≤ (A ^ n) a b := by
  induction n with
  | zero => intro a b; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih a x) (hA x b)

/-- Entrywise positivity of the exponential series for a nonnegative matrix. -/
theorem matrix_exp_nonneg (A : RateMatrix) (hA : ∀ a b, 0 ≤ A a b)
    (a b : State) : 0 ≤ NormedSpace.exp A a b := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) A
  rw [NormedSpace.exp_eq_tsum ℝ]
  change 0 ≤ (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • A ^ n) a b
  rw [Pi.tsum_apply hs,
    Pi.tsum_apply (Pi.summable.mp hs a)]
  exact tsum_nonneg fun n =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (matrix_pow_nonneg A hA n a b)

theorem matrix_exp_scalar (r : ℝ) :
    NormedSpace.exp (r • (1 : RateMatrix)) = Real.exp r • (1 : RateMatrix) := by
  simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
    (NormedSpace.algebraMap_exp_comm (𝔸 := RateMatrix) r).symm

namespace Generator

def transition (G : Generator) (t : ℝ≥0) : RateMatrix :=
  matrixTransition G.rate (t : ℝ)

theorem transition_nonneg (G : Generator) (t : ℝ≥0) (a b : State) :
    0 ≤ G.transition t a b := by
  let c : ℝ := ∑ i, |G.rate i i|
  have hc (i : State) : |G.rate i i| ≤ c :=
    Finset.single_le_sum (fun j _ => abs_nonneg (G.rate j j)) (Finset.mem_univ i)
  have hA : ∀ i j, 0 ≤ (G.rate + c • (1 : RateMatrix)) i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ite_true, smul_eq_mul,
        mul_one]
      linarith [hc i, neg_abs_le (G.rate i i)]
    · simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hij,
        smul_eq_mul, mul_zero, add_zero] using G.offdiag i j hij
  have hscaled : ∀ i j, 0 ≤ ((t : ℝ) • (G.rate + c • (1 : RateMatrix))) i j :=
    fun i j => mul_nonneg t.property (hA i j)
  have heq : (t : ℝ) • G.rate =
      (-(t : ℝ) * c) • (1 : RateMatrix) +
        (t : ℝ) • (G.rate + c • (1 : RateMatrix)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : Commute ((-(t : ℝ) * c) • (1 : RateMatrix))
      ((t : ℝ) • (G.rate + c • (1 : RateMatrix))) := by
    show _ * _ = _ * _
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul, mul_comm]
  unfold transition matrixTransition
  rw [heq, Matrix.exp_add_of_commute _ _ hcomm, matrix_exp_scalar,
    Matrix.smul_mul, one_mul]
  exact mul_nonneg (Real.exp_pos _).le (matrix_exp_nonneg _ hscaled a b)

theorem transition_row_sum (G : Generator) (t : ℝ≥0) (a : State) :
    ∑ b, G.transition t a b = 1 := by
  let J : RateMatrix := fun _ _ => 1
  have h : SemiconjBy J (0 : RateMatrix) ((t : ℝ) • G.rate) := by
    show J * 0 = ((t : ℝ) • G.rate) * J
    rw [mul_zero]
    ext i j
    simp only [Matrix.zero_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, J, mul_one, ← Finset.mul_sum, G.row_sum, mul_zero]
  have he : J * NormedSpace.exp (0 : RateMatrix) =
      NormedSpace.exp ((t : ℝ) • G.rate) * J := h.exp_right
  rw [NormedSpace.exp_zero, mul_one] at he
  have ha := congrArg (fun M : RateMatrix => M a 0) he
  simpa only [Matrix.mul_apply, J, mul_one, transition, matrixTransition] using ha.symm

theorem transition_reversible (G : Generator) (t : ℝ≥0) (a b : State) :
    G.freq.prob a * G.transition t a b = G.freq.prob b * G.transition t b a := by
  let D := Matrix.diagonal G.freq.prob
  have h : SemiconjBy D ((t : ℝ) • G.rate) (((t : ℝ) • G.rate).transpose) := by
    show D * ((t : ℝ) • G.rate) = (((t : ℝ) • G.rate).transpose) * D
    ext i j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul]
    calc
      G.freq.prob i * ((t : ℝ) * G.rate i j) =
          (t : ℝ) * (G.freq.prob i * G.rate i j) := by ring
      _ = (t : ℝ) * (G.freq.prob j * G.rate j i) := by rw [G.reversible]
      _ = (t : ℝ) * G.rate j i * G.freq.prob j := by ring
  have he := congrArg (fun M : RateMatrix => M a b) h.exp_right
  simpa only [Matrix.exp_transpose, D, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply, transition, matrixTransition, mul_comm] using he

theorem transition_zero (G : Generator) (a b : State) :
    G.transition 0 a b = if a = b then 1 else 0 := by
  simp only [transition, matrixTransition, NNReal.coe_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_apply]

theorem transition_add (G : Generator) (s t : ℝ≥0) (a b : State) :
    G.transition (s + t) a b = ∑ x, G.transition s a x * G.transition t x b := by
  have hcomm : Commute ((s : ℝ) • G.rate) ((t : ℝ) • G.rate) := by
    show _ * _ = _ * _
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
  simp only [transition, matrixTransition, NNReal.coe_add, add_smul,
    Matrix.exp_add_of_commute _ _ hcomm, Matrix.mul_apply]

/-- Every standard GTR generator supplies the common semigroup used by the
all-alignment upper bound; stochasticity is proved, not assumed as an extra axiom. -/
def toSemigroup (G : Generator) : ReversibleSemigroup where
  freq := G.freq
  kernel := G.transition
  nonneg := G.transition_nonneg
  row_sum := G.transition_row_sum
  reversible := G.transition_reversible
  zero := G.transition_zero
  add := G.transition_add

end Generator
end GTRAlignment
