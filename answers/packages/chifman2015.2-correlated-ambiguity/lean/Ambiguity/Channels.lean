import Ambiguity.Defs

noncomputable section
namespace Ambiguity
open scoped BigOperators Matrix Kronecker Matrix.Norms.Frobenius

lemma applyKernel_sub {X Y : Type*} [Fintype X] (K : Matrix Y X ℝ) (p q : X → ℝ) :
    applyKernel K (p-q) = applyKernel K p - applyKernel K q := by
  ext y
  simp [applyKernel, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

lemma applyKernel_probability {X Y : Type*} [Fintype X] [Fintype Y]
    {K : Matrix Y X ℝ} (hK : Stochastic K) {p : X → ℝ} (hp : Probability p) :
    Probability (applyKernel K p) := by
  constructor
  · intro y; exact Finset.sum_nonneg fun x _ => mul_nonneg (hK.1 y x) (hp.1 x)
  · simp only [applyKernel, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hK.2, one_mul]
    exact hp.2

/-- A column-sum bound for a possibly signed decoder. -/
theorem signed_kernel_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Matrix Y X ℝ) (p q : X → ℝ) (L : ℝ)
    (hL : ∀ x, ∑ y, |K y x| ≤ L) :
    l1dist (applyKernel K p) (applyKernel K q) ≤ L * l1dist p q := by
  unfold l1dist
  calc
    _ = ∑ y, |∑ x, K y x * (p x - q x)| := by
      simp [applyKernel, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ y, ∑ x, |K y x| * |p x - q x| := by
      apply Finset.sum_le_sum; intro y _
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun x => K y x * (p x-q x)) Finset.univ
    _ = ∑ x, (∑ y, |K y x|) * |p x-q x| := by
      rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ ≤ ∑ x, L * |p x-q x| := by
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hL x) (abs_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

theorem stochastic_contraction {X Y : Type*} [Fintype X] [Fintype Y]
    {K : Matrix Y X ℝ} (hK : Stochastic K) (p q : X → ℝ) :
    l1dist (applyKernel K p) (applyKernel K q) ≤ l1dist p q := by
  have h := signed_kernel_bound K p q 1 (fun x => by
    simp_rw [abs_of_nonneg (hK.1 _ x)]; exact le_of_eq (hK.2 x))
  simpa using h

lemma product_stochastic {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]
    (M : I → Matrix α α ℝ) (hM : ∀ i, Stochastic (M i)) :
    Stochastic (productKernel M) := by
  constructor
  · intro y x; exact Finset.prod_nonneg fun i _ => (hM i).1 _ _
  · intro x
    unfold productKernel
    rw [← Fintype.prod_sum (fun (i : I) (y : α) => M i y (x i))]
    have hs : ∀ i, (∑ y, M i y (x i)) = 1 := fun i => (hM i).2 (x i)
    simp_rw [hs]; simp

lemma delta_product {I α : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]
    (y x : I → α) :
    (∏ i, (if y i = x i then (1 : ℝ) else 0)) = if y = x then 1 else 0 := by
  classical
  by_cases h : y=x
  · subst y; simp
  · have hex : ∃ i, y i ≠ x i := by
      by_contra hh
      push_neg at hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hex
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Independent coordinate decoders invert the full pattern channel. -/
theorem product_inverse {I α : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [DecidableEq α] (M N : I → Matrix α α ℝ)
    (h : ∀ i, N i * M i = 1) :
    productKernel N * productKernel M = 1 := by
  ext y x
  simp only [Matrix.mul_apply, productKernel, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun (i : I) (j : α) => N i (y i) j * M i j (x i))]
  calc
    _ = ∏ i, (1 : Matrix α α ℝ) (y i) (x i) := by
      apply Finset.prod_congr rfl; intro i _
      exact congrArg (fun A : Matrix α α ℝ => A (y i) (x i)) (h i)
    _ = _ := by simp only [Matrix.one_apply]; exact delta_product y x

lemma seed_idempotent {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    seedMatrix u * seedMatrix u = seedMatrix u := by
  ext i j
  simp [Matrix.mul_apply, seedMatrix, ← Finset.mul_sum]

/-- The channel really is uniform distribution of the observed finite set,
including the singleton case; the true state belongs to that set. -/
lemma code_distribution {α : Type*} [DecidableEq α] (u x y : α) :
    x ∈ ({x,u} : Finset α) ∧
      codeVector ({x,u} : Finset α) y = ambiguityMatrix u y x := by
  constructor
  · simp
  · by_cases hxu : x=u
    · subst x
      by_cases hy : y=u <;>
        norm_num [codeVector,ambiguityMatrix,seedMatrix,Matrix.one_apply,hy]
    · by_cases hyx : y=x
      · subst y
        simp [codeVector,ambiguityMatrix,seedMatrix,Matrix.one_apply,hxu]
      · by_cases hyu : y=u
        · subst y
          simp [codeVector,ambiguityMatrix,seedMatrix,Matrix.one_apply,hxu,Ne.symm hxu]
        · simp [codeVector,ambiguityMatrix,seedMatrix,Matrix.one_apply,hxu,hyx,hyu]

theorem ambiguity_inverse {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    inverseMatrix u * ambiguityMatrix u = 1 ∧
      ambiguityMatrix u * inverseMatrix u = 1 := by
  have he := seed_idempotent u
  constructor <;>
    simp only [inverseMatrix, ambiguityMatrix, mul_smul_comm, smul_mul_assoc,
      smul_smul, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, he] <;>
    module

lemma ambiguity_stochastic {α : Type*} [Fintype α] [DecidableEq α] (u : α) :
    Stochastic (ambiguityMatrix u) := by
  constructor
  · intro y x
    simp only [ambiguityMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      seedMatrix, smul_eq_mul]
    positivity
  · intro x
    norm_num [ambiguityMatrix, seedMatrix, Matrix.one_apply, ← Finset.mul_sum,
      Finset.sum_add_distrib]

/-- Correcting each recorded design before pooling also allows its latent law to vary. -/
theorem correct_mixture {D X : Type*} [Fintype D] [Fintype X] [DecidableEq X]
    (w : D → ℝ) (p : D → X → ℝ) (K R : D → Matrix X X ℝ)
    (h : ∀ d, R d * K d = 1) :
    (fun x => ∑ d, w d * applyKernel (R d) (applyKernel (K d) (p d)) x) =
      fun x => ∑ d, w d * p d x := by
  ext x
  apply Finset.sum_congr rfl; intro d _
  congr 1
  change ((R d).mulVec ((K d).mulVec (p d))) x = p d x
  rw [Matrix.mulVec_mulVec, h d, Matrix.one_mulVec]

/-- For the explicit ambiguity mechanism, correction is exact for every site. -/
theorem recover_pattern {α : Type*} [Fintype α] [DecidableEq α]
    (u : Fin 4 → α) (x : Pattern α) :
    applyKernel (productKernel fun i => inverseMatrix (u i))
      (fun y => ∏ i, ambiguityMatrix (u i) (y i) (x i)) =
      fun y => if y=x then 1 else 0 := by
  have h := product_inverse (fun i => ambiguityMatrix (u i))
    (fun i => inverseMatrix (u i)) (fun i => (ambiguity_inverse (u i)).1)
  funext y
  have hh := congrArg (fun A : Matrix (Pattern α) (Pattern α) ℝ => A y x) h
  simpa [applyKernel, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    productKernel, Matrix.one_apply] using hh

theorem empirical_exact_correction {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (u : Fin n → Fin 4 → α) (x : Fin n → Pattern α) :
    (fun y => (∑ t, applyKernel (productKernel fun i => inverseMatrix (u t i))
      (fun z => ∏ i, ambiguityMatrix (u t i) (z i) (x t i)) y) / n) =
      fun y => (∑ t, if y=x t then (1 : ℝ) else 0) / n := by
  ext y
  simp_rw [recover_pattern]

end Ambiguity
