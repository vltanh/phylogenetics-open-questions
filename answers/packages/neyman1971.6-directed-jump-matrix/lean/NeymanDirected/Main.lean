module

public import NeymanDirected.Defs

@[expose] public section

namespace NeymanDirected

private theorem stochastic_mul {α : Type*} [Fintype α]
    {P Q : Matrix α α ℝ} (hP : Stochastic P) (hQ : Stochastic Q) :
    Stochastic (P * Q) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j))
  · intro i
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ.2, mul_one]
    exact hP.2 i

private theorem stochastic_pow {α : Type*} [Fintype α] [DecidableEq α]
    {R : Matrix α α ℝ} (hR : Stochastic R) (k : ℕ) : Stochastic (R ^ k) := by
  induction k with
  | zero => simp [Stochastic, Matrix.one_apply, apply_ite (fun x : ℝ => 0 ≤ x)]
  | succ k ih => simpa only [pow_succ] using stochastic_mul ih hR

theorem generator_entries {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate : ℝ) (hR : Stochastic R) (hdiag : ∀ i, R i i = 0) :
    (∀ i, generator R rate i i = -rate) ∧
      (∀ i j, i ≠ j → generator R rate i j = rate * R i j) ∧
      ∀ i, ∑ j, generator R rate i j = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [generator, hdiag, Matrix.smul_apply]
  · intro i j h
    simp [generator, h, Matrix.smul_apply]
  · intro i
    simp only [generator, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hR.2, Matrix.one_apply]
    simp

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem exp_scalar_identity {α : Type*} [Fintype α] [DecidableEq α] (x : ℝ) :
    NormedSpace.exp (x • (1 : Matrix α α ℝ)) = Real.exp x • 1 := by
  rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
    ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one]

theorem kernel_eq_poisson {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate t : ℝ) :
    kernel R rate t = poissonKernel R (rate * t) := by
  let x := rate * t
  have hexponent : t • generator R rate = (-x) • (1 : Matrix α α ℝ) + x • R := by
    rw [generator, smul_smul, mul_comm t rate, smul_sub, sub_eq_add_neg, neg_smul, add_comm]
  have hc : Commute ((-x) • (1 : Matrix α α ℝ)) (x • R) := by
    simp [Commute, SemiconjBy, smul_smul]
  unfold kernel poissonKernel
  rw [hexponent, Matrix.exp_add_of_commute _ _ hc, exp_scalar_identity, Matrix.smul_mul,
    Matrix.one_mul, NormedSpace.exp_eq_tsum ℝ]
  simp only [smul_pow, smul_smul, div_eq_mul_inv, mul_comm, x]

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
private theorem poisson_summable {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (x : ℝ) :
    Summable fun k : ℕ => (x ^ k / (k.factorial : ℝ)) • R ^ k := by
  simpa only [smul_pow, smul_smul, div_eq_mul_inv, mul_comm] using
    NormedSpace.expSeries_summable' (𝕂 := ℝ) (x • R)

set_option backward.isDefEq.respectTransparency false in
private theorem poisson_apply {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (x : ℝ) (i j : α) :
    poissonKernel R x i j = Real.exp (-x) *
      ∑' k : ℕ, (x ^ k / (k.factorial : ℝ)) * (R ^ k) i j := by
  have hs := poisson_summable R x
  have hi := Pi.summable.mp hs i
  simp only [poissonKernel, Matrix.smul_apply, smul_eq_mul]
  rw [Pi.tsum_apply (x := i) hs, Pi.tsum_apply (x := j) hi]
  rfl

theorem kernel_stochastic {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate t : ℝ) (hR : Stochastic R) (hr : 0 ≤ rate) (ht : 0 ≤ t) :
    Stochastic (kernel R rate t) := by
  rw [kernel_eq_poisson]
  let x := rate * t
  change Stochastic (poissonKernel R x)
  have hx : 0 ≤ x := mul_nonneg hr ht
  constructor
  · intro i j
    rw [poisson_apply]
    exact mul_nonneg (Real.exp_pos _).le
      (tsum_nonneg fun k => mul_nonneg (div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _))
        ((stochastic_pow hR k).1 i j))
  · intro i
    have hs := Pi.summable.mp (poisson_summable R x) i
    have he (j : α) : Summable (fun k : ℕ => (x ^ k / (k.factorial : ℝ)) * (R ^ k) i j) :=
      Pi.summable.mp hs j
    simp_rw [poisson_apply]
    rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun j _ => he j)]
    simp_rw [← Finset.mul_sum, (stochastic_pow hR _).2 i, mul_one]
    rw [← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x, ← Real.exp_eq_exp_ℝ,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem kernel_zero {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix α α ℝ) (rate : ℝ) : kernel R rate 0 = 1 := by
  simp [kernel, NormedSpace.exp_zero]

theorem classify_equalities {α : Type*} [DecidableEq α] (x : α × α × α) :
    (classify x = .allDistinct ↔ x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2) ∧
    (classify x = .firstDifferent ↔ x.2.1 = x.2.2 ∧ x.1 ≠ x.2.1) ∧
    (classify x = .secondDifferent ↔ x.1 = x.2.2 ∧ x.1 ≠ x.2.1) ∧
    (classify x = .thirdDifferent ↔ x.1 = x.2.1 ∧ x.1 ≠ x.2.2) ∧
    (classify x = .allEqual ↔ x.1 = x.2.1 ∧ x.1 = x.2.2) := by
  obtain ⟨a,b,c⟩ := x
  by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c <;>
    simp [classify, hab, hac, hbc, eq_comm]

set_option backward.isDefEq.respectTransparency false in
private theorem leafMass_total {α : Type*} [Fintype α]
    (μ : α → ℝ) (out stem sister : Matrix α α ℝ)
    (hμ : RootLaw μ) (ho : Stochastic out) (ht : Stochastic stem)
    (hs : Stochastic sister) :
    ∑ x : α × α × α, leafMass μ out stem sister x = 1 := by
  have htip (i j : α) :
      ∑ x : α × α × α, out i x.1 * sister j x.2.1 * sister j x.2.2 = 1 := by
    have hc (a b : α) :
        (∑ c, out i a * sister j b * sister j c) = out i a * sister j b := by
      rw [← Finset.mul_sum, hs.2, mul_one]
    simp_rw [Fintype.sum_prod_type, hc, ← Finset.mul_sum, hs.2, mul_one]
    exact ho.2 i
  have hfac (i j : α) (x : α × α × α) :
      μ i * out i x.1 * stem i j * sister j x.2.1 * sister j x.2.2 =
        (μ i * stem i j) * (out i x.1 * sister j x.2.1 * sister j x.2.2) := by
    ring
  simp_rw [leafMass, hfac]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (α × α × α))),
    ← Finset.mul_sum, htip, mul_one, ← Finset.mul_sum, ht.2, mul_one, hμ.2]

theorem cells_probability {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) (out stem sister : Matrix α α ℝ)
    (hμ : RootLaw μ) (ho : Stochastic out) (ht : Stochastic stem)
    (hs : Stochastic sister) :
    (∀ h : Cell, 0 ≤ cellMass μ out stem sister h) ∧ ∑ h, cellMass μ out stem sister h = 1 := by
  constructor
  · intro h
    unfold cellMass leafMass
    apply Finset.sum_nonneg
    intro x _
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hμ.1 i) (ho.1 i x.1))
        (ht.1 i j)) (hs.1 j x.2.1)) (hs.1 j x.2.2)
  · unfold cellMass
    rw [Finset.sum_fiberwise _ classify]
    exact leafMass_total μ out stem sister hμ ho ht hs

theorem sister_cells_equal {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) (out stem sister : Matrix α α ℝ) :
    cellMass μ out stem sister .secondDifferent = cellMass μ out stem sister .thirdDifferent := by
  let swap : (α × α × α) ≃ (α × α × α) := (Equiv.refl α).prodCongr (Equiv.prodComm α α)
  have hs (x : α × α × α) :
      classify (swap x) = .secondDifferent ↔ classify x = .thirdDifferent := by
    rw [(classify_equalities (swap x)).2.2.1, (classify_equalities x).2.2.2.1]
    rfl
  have hm (x : α × α × α) : leafMass μ out stem sister (swap x) = leafMass μ out stem sister x := by
    unfold leafMass
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change μ i * out i x.1 * stem i j * sister j x.2.2 * sister j x.2.1 =
      μ i * out i x.1 * stem i j * sister j x.2.1 * sister j x.2.2
    ring
  simp only [cellMass, Finset.sum_filter]
  calc
    _ = ∑ x, if classify (swap x) = .secondDifferent then leafMass μ out stem sister (swap x)
        else 0 := (Equiv.sum_comp swap fun x =>
          if classify x = .secondDifferent then leafMass μ out stem sister x else 0).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by simp [hs x, hm x]

theorem binary_distinct_cell_zero (μ : Fin 2 → ℝ)
    (out stem sister : Matrix (Fin 2) (Fin 2) ℝ) :
    cellMass μ out stem sister .allDistinct = 0 := by
  have h (x : Fin 2 × Fin 2 × Fin 2) : classify x ≠ .allDistinct := by
    obtain ⟨a,b,c⟩ := x
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  simp [cellMass, h]

private theorem exp_idempotent {α : Type*} [Fintype α] [DecidableEq α]
    (E : Matrix α α ℝ) (he : IsIdempotentElem E) (x : ℝ) :
    NormedSpace.exp (x • E) = 1 + (Real.exp x - 1) • E := by
  have htail : (∑' k : ℕ, x ^ (k + 1) / ((k + 1).factorial : ℝ)) = Real.exp x - 1 := by
    have hs := (Real.summable_pow_div_factorial x).sum_add_tsum_nat_add 1
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    norm_num at hs
    linarith
  rw [NormedSpace.exp_eq_tsum ℝ]
  simp only [smul_pow, smul_smul, mul_comm, ← div_eq_mul_inv]
  rw [← (poisson_summable E x).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero,
    one_smul, he.pow_succ_eq]
  have hs := (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial x)
  rw [hs.tsum_smul_const E, htail]

set_option backward.isDefEq.respectTransparency false in
theorem symmetric_kernel {α : Type*} [Fintype α] [DecidableEq α]
    (hsize : 1 < Fintype.card α) (rate t : ℝ) (i j : α) :
    kernel (uniformDestination : Matrix α α ℝ) rate t i j =
      (1 - Real.exp (-(rate * t * (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) - 1)))) /
          (Fintype.card α : ℝ) +
        (if i = j then Real.exp (-(rate * t * (Fintype.card α : ℝ) /
          ((Fintype.card α : ℝ) - 1))) else 0) := by
  let n := (Fintype.card α : ℝ)
  let x := -(rate * t * n / (n - 1))
  let P : Matrix α α ℝ := fun _ _ => 1 / n
  have hn' : 1 < (Fintype.card α : ℝ) := by exact_mod_cast hsize
  change 1 < n at hn'
  have hn : n ≠ 0 := by linarith
  have hd : n - 1 ≠ 0 := by linarith
  have hP : P * P = P := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [P, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change n * (1 / n * (1 / n)) = 1 / n
    field_simp
  have hE : IsIdempotentElem (1 - P) := by
    unfold IsIdempotentElem
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, sub_zero]
  have hP_apply (a b : α) : (1 - P) a b = (if a = b then 1 else 0) - 1 / n := by
    rw [Matrix.sub_apply, Matrix.one_apply]
  have hgen : t • generator (uniformDestination : Matrix α α ℝ) rate = x • (1 - P) := by
    ext a b
    by_cases hab : a = b
    · simp only [generator, uniformDestination, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        hP_apply, Matrix.one_apply, hab, ite_true, x]
      change t * (rate * (0 - 1)) = -(rate * t * n / (n - 1)) * (1 - 1 / n)
      field_simp
      ring
    · simp only [generator, uniformDestination, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        hP_apply, Matrix.one_apply, hab, ite_false, x]
      change t * (rate * (1 / (n - 1) - 0)) = -(rate * t * n / (n - 1)) * (0 - 1 / n)
      field_simp
      ring
  change kernel (uniformDestination : Matrix α α ℝ) rate t i j =
    (1 - Real.exp x) / n + if i = j then Real.exp x else 0
  rw [kernel, hgen, exp_idempotent _ hE]
  by_cases hij : i = j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP_apply, Matrix.one_apply,
      hij, ite_true, ite_false] <;> field_simp <;> ring

end NeymanDirected
