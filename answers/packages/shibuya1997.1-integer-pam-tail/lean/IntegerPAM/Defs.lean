import Mathlib

/-! Finite, exactly grouped real exponential polynomials.  This file contains
only definitions and elementary representation identities, not tail assumptions. -/
noncomputable section
open scoped BigOperators
namespace IntegerPAM

abbrev ExpPoly := MonoidAlgebra ℝ ℝ

def powerHom (n : ℕ) : ℝ →* ℝ where
  toFun b := b ^ n
  map_one' := one_pow n
  map_mul' x y := mul_pow x y n

def evalHom (n : ℕ) : ExpPoly →ₐ[ℝ] ℝ :=
  MonoidAlgebra.lift ℝ ℝ ℝ (powerHom n)

abbrev eval (f : ExpPoly) (n : ℕ) : ℝ := evalHom n f

@[simp] theorem eval_single (b c : ℝ) (n : ℕ) :
    eval (MonoidAlgebra.single b c) n = c * b ^ n := by
  change MonoidAlgebra.lift ℝ ℝ ℝ (powerHom n) (MonoidAlgebra.single b c) = _
  rw [MonoidAlgebra.lift_single]
  rfl

@[simp] theorem eval_add (f g : ExpPoly) (n : ℕ) :
    eval (f + g) n = eval f n + eval g n := map_add (evalHom n) f g
@[simp] theorem eval_sub (f g : ExpPoly) (n : ℕ) :
    eval (f - g) n = eval f n - eval g n := map_sub (evalHom n) f g
@[simp] theorem eval_mul (f g : ExpPoly) (n : ℕ) :
    eval (f * g) n = eval f n * eval g n := map_mul (evalHom n) f g
@[simp] theorem eval_one (n : ℕ) : eval 1 n = 1 := map_one (evalHom n)
@[simp] theorem eval_zero (n : ℕ) : eval 0 n = 0 := map_zero (evalHom n)

 theorem eval_sum (f : ExpPoly) (n : ℕ) :
    eval f n = ∑ b ∈ f.coeff.support, f.coeff b * b ^ n := by
  change MonoidAlgebra.lift ℝ ℝ ℝ (powerHom n) f = _
  rw [MonoidAlgebra.lift_apply]
  rfl

/-- The coefficient at each nonpositive base vanishes. -/
def PositiveBases (f : ExpPoly) : Prop := ∀ b : ℝ, b ≤ 0 → f.coeff b = 0

def NonnegativeBases (f : ExpPoly) : Prop := ∀ b : ℝ, b < 0 → f.coeff b = 0

 theorem positive_of_support (f : ExpPoly)
    (h : ∀ b ∈ f.coeff.support, 0 < b) : PositiveBases f := by
  intro b hb
  by_contra hc
  exact (not_lt_of_ge hb) (h b (Finsupp.mem_support_iff.mpr hc))

 theorem positive_support {f : ExpPoly} (h : PositiveBases f)
    {b : ℝ} (hb : b ∈ f.coeff.support) : 0 < b := by
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hb) (h b (le_of_not_gt hn))

 theorem positive_sub {f g : ExpPoly} (hf : PositiveBases f) (hg : PositiveBases g) :
    PositiveBases (f - g) := by
  intro b hb
  simp [MonoidAlgebra.coeff_sub_apply, hf b hb, hg b hb]

/-- Substitute t = step*m + offset; equal transformed bases are grouped by addition. -/
def subsequence (step offset : ℕ) (f : ExpPoly) : ExpPoly :=
  ∑ b ∈ f.coeff.support,
    MonoidAlgebra.single (b ^ step) (f.coeff b * b ^ offset)

 theorem eval_subsequence (step offset n : ℕ) (f : ExpPoly) :
    eval (subsequence step offset f) n = eval f (step * n + offset) := by
  classical
  unfold subsequence
  simp only [map_sum, eval_single]
  rw [eval_sum f (step * n + offset)]
  apply Finset.sum_congr rfl
  intro b hb
  rw [pow_add, pow_mul]
  ring

 theorem subsequence_positive (step offset : ℕ) (ho : 0 < offset)
    (f : ExpPoly) (hstep : ∀ b : ℝ, b ≠ 0 → 0 < b ^ step) :
    PositiveBases (subsequence step offset f) := by
  classical
  intro r hr
  unfold subsequence
  rw [MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom r) (∑ b ∈ f.coeff.support,
      (MonoidAlgebra.single (b ^ step) (f.coeff b * b ^ offset)).coeff) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  by_cases hzero : b = 0
  · subst b
    simp [Nat.ne_of_gt ho]
  · have hne : b ^ step ≠ r := ne_of_gt (lt_of_le_of_lt hr (hstep b hzero))
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, hne]

 theorem parity_positive (offset : ℕ) (ho : 0 < offset) (f : ExpPoly) :
    PositiveBases (subsequence 2 offset f) := by
  apply subsequence_positive 2 offset ho f
  intro b hb
  exact sq_pos_of_ne_zero hb

 theorem shifted_positive {f : ExpPoly} (hf : NonnegativeBases f) :
    PositiveBases (subsequence 1 1 f) := by
  classical
  intro r hr
  unfold subsequence
  rw [MonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom r) (∑ b ∈ f.coeff.support,
      (MonoidAlgebra.single (b ^ 1) (f.coeff b * b ^ 1)).coeff) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  have hb0 : 0 ≤ b := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hb) (hf b (lt_of_not_ge hn))
  by_cases hzero : b = 0
  · simp [hzero]
  · have hbr : b ≠ r := ne_of_gt (lt_of_le_of_lt hr (lt_of_le_of_ne hb0 (Ne.symm hzero)))
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, hbr]

/-- A finite alignment likelihood: positive fixed gap factor times substitution factors.
Integer multiplicities include the cleared nonnegative rational SP weights. -/
def productPoly.{u} {ι : Type u} (gap : ℝ) (factors : List ι) (table : ι → ExpPoly) : ExpPoly :=
  MonoidAlgebra.single 1 gap * (factors.map table).prod

 theorem eval_product {ι : Type*} (gap : ℝ) (factors : List ι)
    (table : ι → ExpPoly) (n : ℕ) :
    eval (productPoly gap factors table) n =
      gap * (factors.map (fun i => eval (table i) n)).prod := by
  induction factors with
  | nil => simp [productPoly]
  | cons i is ih =>
      simp only [productPoly, List.map_cons, List.prod_cons, eval_mul, eval_single,
        one_pow, mul_one] at ih ⊢
      have hm := (map_list_prod (evalHom n) (is.map table))
      simpa only [List.map_map, Function.comp_def] using
        congrArg (fun z : ℝ => gap * (eval (table i) n * z)) hm

 def Optimal.{u} {A : Type u} (likelihood : A → ExpPoly) (n : ℕ) (a : A) : Prop :=
  ∀ b : A, eval (likelihood b) n ≤ eval (likelihood a) n

end IntegerPAM

namespace IntegerPAM
open scoped BigOperators Pointwise

 theorem nonnegative_single (b c : ℝ) (hb : 0 ≤ b) :
    NonnegativeBases (MonoidAlgebra.single b c) := by
  intro r hr
  have hne : b ≠ r := ne_of_gt (lt_of_lt_of_le hr hb)
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, hne]

 theorem nonnegative_add {f g : ExpPoly} (hf : NonnegativeBases f)
    (hg : NonnegativeBases g) : NonnegativeBases (f + g) := by
  intro b hb
  simp [hf b hb, hg b hb]

 theorem nonnegative_mul {f g : ExpPoly} (hf : NonnegativeBases f)
    (hg : NonnegativeBases g) : NonnegativeBases (f * g) := by
  classical
  intro b hb
  by_contra hc
  have hsupport := MonoidAlgebra.support_coeff_mul_subset f g
    (Finsupp.mem_support_iff.mpr hc)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_mul.mp hsupport
  have hx0 : 0 ≤ x := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hx) (hf x (lt_of_not_ge hn))
  have hy0 : 0 ≤ y := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hy) (hg y (lt_of_not_ge hn))
  exact (not_lt_of_ge (by simpa [hxy] using mul_nonneg hx0 hy0)) hb

 theorem nonnegative_product {ι : Type*} (gap : ℝ) (factors : List ι)
    (table : ι → ExpPoly) (ht : ∀ i, NonnegativeBases (table i)) :
    NonnegativeBases (productPoly gap factors table) := by
  apply nonnegative_mul (nonnegative_single 1 gap (by norm_num))
  induction factors with
  | nil => simpa [MonoidAlgebra.one_def] using nonnegative_single 1 1 (by norm_num)
  | cons i is ih =>
      simpa only [List.map_cons, List.prod_cons] using nonnegative_mul (ht i) ih

end IntegerPAM
