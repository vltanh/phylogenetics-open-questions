module

public import PairedMarkers.Uniform
public import PairedMarkers.Path

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset
open scoped Matrix.Norms.Operator

theorem integrated_likelihood {d : ℕ} {Γ : Type*} [MeasurableSpace Γ]
    (μ : MeasureTheory.Measure Γ) (Ω : Γ → Type*) [∀ γ, Fintype (Ω γ)]
    (R : BlockRates d) (hR : R.Valid) (seen : Fin d → Bool) (x : List (Segment d))
    (y : (γ : Γ) → Ω γ → List (Segment d)) (f g : (γ : Γ) → Ω γ → ℝ)
    (ok : ∀ γ j, Marking R x (y γ j) (f γ j) (g γ j))
    (stop : ∀ γ j i, siteCopies (y γ j) i = if seen i then 1 else 0)
    (finite : MeasureTheory.Integrable (fun γ => ∑ j, g γ j) μ) :
    MeasureTheory.Integrable (fun γ => ∑ j, rootPrior R (y γ j) * f γ j) μ ∧
    (∫ γ, ∑ j, rootPrior R (y γ j) * f γ j ∂μ) =
      frontier R x * boundaryWeight R seen * ∫ γ, ∑ j, g γ j ∂μ := by
  have eq (γ) := conditional_likelihood R hR seen x (y γ) (f γ) (g γ) (ok γ) (stop γ)
  simp_rw [eq]
  exact ⟨finite.const_mul _, MeasureTheory.integral_const_mul _ _⟩

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] in
private theorem action (P : Matrix A A ℝ) (Q : Matrix B B ℝ) (f : A → B)
    (ok : ∀ i b, (∑ j, if f j = b then P i j else 0) = Q (f i) b) (i : A) (v : B → ℝ) :
    (∑ j, P i j * v (f j)) = ∑ b, Q (f i) b * v b := by
  simp_rw [← ok i, sum_mul, ite_mul,zero_mul]
  rw [sum_comm (s := univ (α := B))]
  simp

theorem lump_step (P : Matrix A A ℝ) (Q : Matrix B B ℝ) (f : A → B)
    (ok : ∀ i b, (∑ j, if f j = b then P i j else 0) = Q (f i) b)
    (u : ℝ) (k : ℕ) (i : A) (v : B → ℝ) :
    (∑ j, ((stepMatrix P u)^k) i j * v (f j)) = ∑ b, ((stepMatrix Q u)^k) (f i) b * v b := by
  have step : ∀ i b, (∑ j, if f j = b then stepMatrix P u i j else 0) =
      stepMatrix Q u (f i) b := by
    intro l b
    simp only [stepMatrix,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,ite_add_zero,sum_add_distrib]
    rw [←ok l b,mul_sum]
    congr 1
    · rw [sum_eq_single l]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      simp
    exact sum_congr rfl fun j _ => by split <;> simp
  induction k generalizing i with
  | zero => simp [Matrix.one_apply,ite_mul]
  | succ k ih =>
    rw [pow_succ',pow_succ']
    simp only [Matrix.mul_apply,sum_mul,mul_assoc]
    rw [sum_comm,sum_comm (s := univ (α := B))]
    simp_rw [←mul_sum,ih]
    exact action _ _ f step i (fun b => ∑ z, (stepMatrix Q u ^ k) b z * v z)

theorem lump_exponential (P : Matrix A A ℝ) (Q : Matrix B B ℝ) (f : A → B)
    (ok : ∀ i b, (∑ j, if f j = b then P i j else 0) = Q (f i) b)
    (t : ℝ) (i : A) (v : B → ℝ) :
    (∑ j, NormedSpace.exp (t • P) i j * v (f j)) =
      ∑ b, NormedSpace.exp (t • Q) (f i) b * v b := by
  have l := hasSum_sum (s := univ) fun j _ =>
    (entry_series P 1 t one_pos i j).mul_right (v (f j))
  have r := hasSum_sum (s := univ) fun b _ =>
    (entry_series Q 1 t one_pos (f i) b).mul_right (v b)
  simp_rw [mul_assoc, ←mul_sum] at l r
  simp_rw [lump_step P Q f ok 1 _ i v] at l
  exact l.unique r

end PairedMarkers.Proof
