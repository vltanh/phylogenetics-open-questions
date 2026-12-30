module

public import LinkedConcordance.Systems

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {V : Type*} [Fintype V] [DecidableEq V]

lemma realHasSum (x : ℝ) :
    HasSum (fun a : ℕ => x ^ a / Nat.factorial a) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma poisson_mass (x : ℝ) : HasSum (poissonTerm x) 1 := by
  have h := (realHasSum x).mul_left (Real.exp (-x))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun a => by simp [poissonTerm, mul_div_assoc]

open scoped Matrix.Norms.Operator in
lemma matrixSeries (b : Matrix V V ℝ) (t : ℝ) (i j : V) :
    HasSum (fun a : ℕ => t ^ a / Nat.factorial a * (b ^ a) i j)
      (NormedSpace.exp (t • b) i j) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • b)).map
    (Matrix.entryLinearMap ℝ ℝ i j) (LinearMap.continuous_of_finiteDimensional _)
  refine h.congr_fun fun a => ?_
  simp only [Function.comp_apply, Matrix.entryLinearMap_apply, smul_pow, Matrix.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  ring

lemma matrixScalar (x : ℝ) :
    NormedSpace.exp (x • (1 : Matrix V V ℝ)) = Real.exp x • (1 : Matrix V V ℝ) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (matrixSeries 1 x i j).unique (((realHasSum x).mul_right ((1 : Matrix V V ℝ) i j)).congr_fun
    fun a => by rw [one_pow])

/-- `prop:fixed` The Poisson mixture equals the exponential series entry by entry. -/
theorem uniformization (b : Matrix V V ℝ) (t L : ℝ) (hL : 0 < L) (i j : V) :
    HasSum (fun a : ℕ => poissonTerm (L * t) a * ((1 + L⁻¹ • b) ^ a) i j)
      (epochEntry b t i j) := by
  let p := (1 : Matrix V V ℝ) + L⁻¹ • b
  have e : t • b = -(L * t) • (1 : Matrix V V ℝ) + (L * t) • p := by
    dsimp [p]
    rw [smul_add, neg_smul, neg_add_cancel_left, smul_smul,
      show L * t * L⁻¹ = t by field_simp]
  unfold epochEntry
  rw [(matrixSeries b t i j).tsum_eq, e, Matrix.exp_add_of_commute _ _
    ((Commute.one_left _).smul_left _), matrixScalar, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  exact ((matrixSeries p (L * t) i j).mul_left (Real.exp (-(L * t)))).congr_fun
    fun a => by dsimp [poissonTerm, p]; ring

lemma mixed_apply {p b : Matrix V V ℝ} {x : ℝ}
    (h : ∀ i j, HasSum (fun a : ℕ => poissonTerm x a * (p ^ a) i j) (b i j))
    (v : V → ℝ) (i : V) :
    HasSum (fun a => poissonTerm x a * (p ^ a).mulVec v i) (b.mulVec v i) := by
  have hs := hasSum_sum (s := Finset.univ) (f := fun j a => poissonTerm x a * (p ^ a) i j * v j)
    fun j _ => (h i j).mul_right (v j)
  refine hs.congr_fun fun a => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- `prop:truncation` The omitted Poisson mass controls a fixed epoch in the supremum norm. -/
theorem epoch_truncation {U : Type*} [Fintype U] [DecidableEq U]
    (b : Matrix U U ℝ) (t L : ℝ) (ht : 0 ≤ t) (hL : 0 < L)
    (hp : substochastic (1 + L⁻¹ • b))
    (v : U → ℝ) (hv : ∀ j, |v j| ≤ 1) (bound : ℕ) (i : U) :
    |∑ j, (epochEntry b t i j -
        truncatedEntry (1 + L⁻¹ • b) (L * t) bound i j) * v j| ≤
      1 - ∑ a ∈ Finset.range (bound + 1), poissonTerm (L * t) a := by
  let x := L * t
  let p := (1 : Matrix U U ℝ) + L⁻¹ • b
  have hx : 0 ≤ x := mul_nonneg hL.le ht
  have hs := mixed_apply (b := Matrix.of (epochEntry b t)) (uniformization b t L hL) v i
  have ht' : HasSum (fun a : ℕ => poissonTerm x (a + (bound + 1)) *
      (p ^ (a + (bound + 1))).mulVec v i)
      (∑ j, (epochEntry b t i j - truncatedEntry p x bound i j) * v j) := by
    convert (hasSum_nat_add_iff' (bound + 1)).mpr hs using 1
    simp only [truncatedEntry, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range _)]
  have hm := (hasSum_nat_add_iff' (bound + 1)).mpr (poisson_mass x)
  have hle (a : ℕ) : |poissonTerm x a * (p ^ a).mulVec v i| ≤ poissonTerm x a := by
    have hnn : 0 ≤ poissonTerm x a := by unfold poissonTerm; positivity
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right hnn (substochastic_vec (substochastic_pow hp a) v hv i)
  exact abs_le.mpr ⟨hasSum_le (fun a => (abs_le.mp (hle _)).1) hm.neg ht',
    hasSum_le (fun a => (abs_le.mp (hle _)).2) ht' hm⟩

end LinkedConcordance
