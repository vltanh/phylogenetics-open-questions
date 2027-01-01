module

public import Caster.Consistency
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Matrix.Normed

/-!
# A single-site score from a repeated eigenvalue

On the displayed split each pair of leaves shares an eigenfunction. In a crossed
split, each side of the internal edge sees one copy of each eigenfunction.
The contrast at the endpoints of that edge is a squared determinant.
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics Caster Wastral
open scoped Matrix.Norms.Operator

namespace CasterGTR.Repeated

variable {α : Type*} [Fintype α] [DecidableEq α] {Q : Matrix α α ℝ}
  {π f g h r : α → ℝ} {rate rateF rateG rateH rateR : ℝ}

/-- The generator acts on a mode at decay rate `rate`. -/
def Mode (Q : Matrix α α ℝ) (rate : ℝ) (f : α → ℝ) : Prop :=
  ∀ i, ∑ j, Q i j * f j = -rate * f i

/-- Along one edge, an eigenfunction decays by a scalar factor. -/
theorem Mode.transition_eq (hf : Mode Q rate f) (t : ℝ) (i : α) :
    ∑ j, transition Q t i j * f j = Real.exp (-(rate * t)) * f i := by
  let V : Matrix α Unit ℝ := Matrix.of fun i _ => f i
  let q : Matrix Unit Unit ℝ := algebraMap ℝ (Matrix Unit Unit ℝ) (-rate)
  have hV : Q * V = V * q := by
    ext k u
    simpa [V, q, Matrix.mul_apply, Algebra.algebraMap_eq_smul_one, mul_comm] using hf k
  have he := Matrix.exp_smul_mul_eq_mul_exp_smul hV t
  have hq : t • q = algebraMap ℝ (Matrix Unit Unit ℝ) (-(rate * t)) := by
    simp [q, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  have hscalar : NormedSpace.exp (algebraMap ℝ (Matrix Unit Unit ℝ) (-(rate * t))) =
      algebraMap ℝ (Matrix Unit Unit ℝ) (NormedSpace.exp (-(rate * t))) :=
    (NormedSpace.algebraMap_exp_comm _).symm
  rw [hq, hscalar, ← Real.exp_eq_exp_ℝ] at he
  simpa [transition, V, Matrix.mul_apply, Algebra.algebraMap_eq_smul_one, mul_comm] using
    congrFun (congrFun he i) ()

omit [DecidableEq α] in
private theorem exchangeSums (F : α → α → α → α → α → α → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ u, ∑ v, F a b c d u v =
      ∑ u, ∑ v, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d u v := by
  calc
    _ = ∑ a, ∑ b, ∑ c, ∑ u, ∑ v, ∑ d, F a b c d u v :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        cons_sum_comm3 _
    _ = ∑ a, ∑ b, ∑ u, ∑ v, ∑ c, ∑ d, F a b c d u v :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => cons_sum_comm3 _
    _ = ∑ a, ∑ u, ∑ v, ∑ b, ∑ c, ∑ d, F a b c d u v :=
      sum_congr rfl fun _ _ => cons_sum_comm3 _
    _ = _ := cons_sum_comm3 _

/-- A product of leaf modes separates the pendant lengths from the internal edge. -/
theorem productMean (π : α → ℝ) (hf : Mode Q rateF f) (hg : Mode Q rateG g)
    (hh : Mode Q rateH h) (hr : Mode Q rateR r) (a b c d x : ℝ) :
    cons_quartetMean (quartetPatternProb π Q) a b c d x
      (fun i j k l => f i * g j * h k * r l) =
      Real.exp (-(rateF * a + rateG * b + rateH * c + rateR * d)) *
        ∑ u, ∑ v, π u * transition Q x u v * (f u * g u * h v * r v) := by
  unfold cons_quartetMean quartetPatternProb
  simp only [sum_mul, mul_sum]
  refine (exchangeSums _).trans (sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_)
  calc
    _ = π u * transition Q x u v *
        ((∑ i, transition Q a u i * f i) * ((∑ j, transition Q b u j * g j) *
          ((∑ k, transition Q c v k * h k) * (∑ l, transition Q d v l * r l)))) := by
      simp only [sum_mul]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      ring
    _ = _ := by
      rw [hf.transition_eq, hg.transition_eq, hh.transition_eq, hr.transition_eq]
      simp only [neg_add, Real.exp_add]
      ring

end CasterGTR.Repeated
