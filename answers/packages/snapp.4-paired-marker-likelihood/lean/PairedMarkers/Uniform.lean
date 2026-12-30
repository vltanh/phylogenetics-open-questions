module

public import PairedMarkers.KernelDefs
public import PairedMarkers.Root

public section
noncomputable section
namespace PairedMarkers.Proof
open Finset
open scoped Matrix.Norms.Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem subrate_matrix {S K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (M : Model S K) (hM : M.Valid) : Subrate (processMatrix n M) := by
  classical
  constructor
  · intro x y h
    simp only [processMatrix,rateMatrix,ite_eq_right h]
    exact intensity_nonneg hM _ _
  intro x
  let w := fun y : Box K n => intensity M (multisetOf x) (some (multisetOf y))
  have eq (y : Box K n) :
      processMatrix n M x y ≤
        w y - if x=y then (∑ z,w z) + intensity M (multisetOf x) none else 0 := by
    by_cases h : x=y
    · subst y
      have hp : 0 ≤ w x := intensity_nonneg hM _ _
      simp only [processMatrix,rateMatrix,ite_true]
      unfold w at *
      linarith
    simp [processMatrix,rateMatrix,h,w]
  refine (sum_le_sum (fun i _ => eq i)).trans ?_
  rw [sum_sub_distrib]
  simp [intensity_nonneg hM]

theorem poisson_sum (t : ℝ) : HasSum (poisson t) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (Real.exp (-t))
  rw [←Real.exp_eq_exp_ℝ,Real.exp_neg,inv_mul_cancel₀ (Real.exp_ne_zero t)] at h
  change HasSum (fun k => poisson t k) 1
  simpa only [poisson,Real.exp_neg] using h

set_option backward.isDefEq.respectTransparency false in
theorem uniformization (Q : Matrix A A ℝ) (u t : ℝ) (hu : 0 < u) :
    HasSum (fun k => poisson (t*u) k • (stepMatrix Q u)^k) (NormedSpace.exp (t • Q)) := by
  let P := stepMatrix Q u
  let z := t*u
  have eq : t • Q = (-z) • (1 : Matrix A A ℝ) + z • P := by
    unfold P stepMatrix
    rw [smul_add,←add_assoc,←add_smul,neg_add_cancel,zero_smul,zero_add,smul_smul]
    simp [z,hu.ne']
  have map := NormedSpace.map_exp (algebraMap ℝ (Matrix A A ℝ))
    (continuous_algebraMap _ _) (-z)
  rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,←Real.exp_eq_exp_ℝ] at map
  rw [eq,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _)]
  erw [←map,smul_mul_assoc,one_mul]
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (z • P)).const_smul (Real.exp (-z))
  simpa only [poisson,z,P,smul_pow,smul_smul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h

theorem entry_series (Q : Matrix A A ℝ) (u t : ℝ) (hu : 0 < u) (x y : A) :
    HasSum (fun k => poisson (t*u) k * ((stepMatrix Q u)^k) x y)
      (NormedSpace.exp (t • Q) x y) := by
  let e := Matrix.entryLinearMap ℝ ℝ x y
  have hc : Continuous e := e.continuous_of_finiteDimensional
  have h := (uniformization Q u t hu).map e hc
  simpa [e,Function.comp_def] using h

theorem step_subprob (Q : Matrix A A ℝ) (hQ : Subrate Q)
    (u : ℝ) (hu : 0 < u) (cap : ∀ x, - Q x x ≤ u) : Subprob (stepMatrix Q u) := by
  constructor
  · intro x y
    simp only [stepMatrix,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases h : x=y
    · subst y
      rw [ite_eq_left rfl]
      have aux := mul_le_mul_of_nonneg_left (cap x) (inv_pos.mpr hu).le
      rw [inv_mul_cancel₀ hu.ne',mul_neg] at aux
      linarith
    rw [ite_eq_right h,zero_add]
    exact mul_nonneg (inv_pos.mpr hu).le (hQ.1 x y h)
  intro x
  simp only [stepMatrix,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
    sum_add_distrib,←mul_sum,sum_ite_eq,mem_univ,ite_true]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hu).le (hQ.2 x))

theorem subprob_powers (P : Matrix A A ℝ) (hp : Subprob P) (k : ℕ) : Subprob (P ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    constructor
    · intro x y
      rw [Matrix.one_apply]
      split <;> simp
    intro x
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    constructor
    · intro x y
      rw [Matrix.mul_apply]
      exact sum_nonneg fun j _ => mul_nonneg (ih.1 x j) (hp.1 j y)
    intro x
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) (ih.2 x)
    intro j _
    rw [←mul_sum]
    exact mul_le_of_le_one_right (ih.1 x j) (hp.2 j)

theorem kernel_subprob (Q : Matrix A A ℝ) (hQ : Subrate Q) (t : ℝ) (ht : 0 ≤ t) :
    Subprob (NormedSpace.exp (t • Q)) := by
  let u := 1 + ∑ i, |Q i i|
  have hu : 0 < u := by unfold u; positivity
  have cap (x) : -Q x x ≤ u := by
    have le := single_le_sum (f := fun i => |Q i i|) (fun i _ => abs_nonneg _) (mem_univ x)
    exact (neg_le_abs _).trans (le.trans (le_add_of_nonneg_left zero_le_one))
  have p := step_subprob Q hQ u hu cap
  have nn (k : ℕ) : 0 ≤ poisson (t*u) k := by unfold poisson; positivity
  constructor
  · intro x y
    exact HasSum.nonneg (fun k => mul_nonneg (nn k) ((subprob_powers _ p k).1 x y))
      (entry_series Q u t hu x y)
  intro x
  have row := hasSum_sum (s := univ) (fun y _ => entry_series Q u t hu x y)
  refine hasSum_le (fun k => ?_) row (poisson_sum (t*u))
  rw [←mul_sum]
  exact mul_le_of_le_one_right (nn k) ((subprob_powers _ p k).2 x)

theorem propagation_subprob {S K : Type} [Fintype K] [DecidableEq K] (n : ℕ)
    (M : Model S K) (hM : M.Valid) (t : ℝ) (ht : 0 ≤ t) :
    Subprob (propagator n M t) :=
  kernel_subprob _ (subrate_matrix n M hM) t ht

end PairedMarkers.Proof
