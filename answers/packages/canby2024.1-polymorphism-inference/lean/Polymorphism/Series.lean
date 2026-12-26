module
public import Polymorphism.Definitions
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public noncomputable section
namespace Polymorphism
open Finset Filter Topology

open scoped Matrix.Norms.Operator
open NormedSpace
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma sumEntry {f : ℕ → Matrix I I ℝ} {A : Matrix I I ℝ}
    (h : HasSum f A) (x y : I) : HasSum (fun i => f i x y) (A x y) := by
  let proj : Matrix I I ℝ →+ ℝ := ⟨⟨fun M => M x y,rfl⟩,fun _ _ => rfl⟩
  have cont : Continuous proj := by
    change Continuous (fun M : Matrix I I ℝ => M x y)
    fun_prop
  exact h.map proj cont

lemma scalarId (t : ℝ) : exp (t • (1 : Matrix I I ℝ)) = Real.exp t • (1 : Matrix I I ℝ) := by
  have s := (exp_series_hasSum_exp' (𝕂 := ℝ) t).smul_const (1 : Matrix I I ℝ)
  rw [Real.exp_eq_exp_ℝ]
  apply (exp_series_hasSum_exp' (𝕂 := ℝ) _).unique
  simpa only [smul_pow, one_pow, smul_smul, smul_eq_mul] using! s

lemma uniformSum (Q : Matrix I I ℝ) (r t : ℝ) (hr : 0 < r) (x y : I) :
    HasSum (fun n => poissonMass (r*t) n * transitionTerm Q r n x y)
      (exp (t • Q) x y) := by
  let P := 1 + r⁻¹ • Q
  have commute : Commute ((-(r*t)) • (1 : Matrix I I ℝ)) ((r*t) • P) :=
    ((Commute.one_left P).smul_left _).smul_right _
  have form : t • Q = (-(r*t)) • (1 : Matrix I I ℝ) + (r*t) • P := by
    unfold P
    rw [smul_add, smul_smul, neg_smul, neg_add_cancel_left, mul_comm r t, mul_assoc,
      mul_inv_cancel₀ hr.ne',mul_one]
  rw [form, Matrix.exp_add_of_commute _ _ commute, scalarId, Matrix.smul_mul, one_mul]
  have h := sumEntry ((exp_series_hasSum_exp' (𝕂 := ℝ) ((r*t) • P)).const_smul
    (Real.exp (-(r*t)))) x y
  convert h using 1 <;> try rfl
  funext j
  simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, poissonMass, transitionTerm, P]
  ring

def kernel (Q : Matrix I I ℝ) (r t : ℝ) : Matrix I I ℝ := transition Q r t

lemma transitionExp (Q : Matrix I I ℝ) (r t : ℝ) (hr : 0 < r) :
    kernel Q r t = exp (t • Q) := by
  ext x y
  exact (uniformSum Q r t hr x y).tsum_eq

lemma compose (Q : Matrix I I ℝ) (r t u : ℝ) (hr : 0 < r) :
    kernel Q r (t+u) = kernel Q r t * kernel Q r u := by
  rw [transitionExp Q r _ hr, transitionExp Q r _ hr, transitionExp Q r _ hr, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl Q).smul_left t).smul_right u)

end Polymorphism
