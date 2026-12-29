module

public import LogDetBound.Site
public import LogDetBound.DrawDefs

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem selection_bound (γ : ℝ) (h : 0 ≤ γ) (h' : γ ≤ 1)
    (f g : Bool → ℝ) (hle : ∀ i, f i ≤ g i) :
    (∑ i, choice γ i * f i) ≤ ∑ i, choice γ i * g i := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (hle i)
  cases i
  · exact sub_nonneg.mpr h'
  · exact h

omit [Fintype ι] [DecidableEq ι] in
theorem selection_positive (γ : ℝ) (h : 0 ≤ γ) (h' : γ ≤ 1)
    (f : Bool → ℝ) (hf : ∀ i, 0 < f i) :
    0 < ∑ i, choice γ i * f i := by
  simp only [Fintype.sum_bool,choice,↓reduceIte,Bool.false_eq_true]
  rcases h.eq_or_lt with hz|hp
  · simpa [← hz] using hf false
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (hf true))
      (mul_nonneg (sub_nonneg.mpr h') (hf false).le)

omit [Fintype ι] [DecidableEq ι] in
theorem selection_constant (γ a : ℝ) : (∑ i, choice γ i * a) = a := by
  simp [choice]
  ring

omit [DecidableEq ι] in
theorem outgroup_time_pos (d : Draw ι) (i : Bool) : 0 < outgroupTime d i := by
  cases i
  · exact d.tail_pos
  · exact lt_min d.shared_pos d.tail_pos

omit [DecidableEq ι] in
theorem sister_time_pos (d : Draw ι) (i j : Bool) : 0 < sisterTime d i j := by
  apply lt_min d.early_pos
  split
  · split
    · exact lt_min d.right_pos (outgroup_time_pos d true)
    · exact lt_min d.left_pos d.tail_pos
  · exact d.tail_pos

theorem sister_expansion (d : Draw ι) (x y : ι → ℝ) :
    bilinear (sisterSite d) x y =
      ∑ i, choice d.γ i * ∑ j, choice d.γ j *
        bilinear (pairSite d.rate (sisterTime d i j)) x y := by
  simp only [bilinear, sisterSite, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem cross_expansion (d : Draw ι) (x y : ι → ℝ) :
    bilinear (crossSite d) x y =
      ∑ i, choice d.γ i * bilinear (pairSite d.rate (outgroupTime d i)) x y := by
  simp only [bilinear, crossSite, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul,
    smul_eq_mul]

theorem conditional_symmetry (d : Draw ι) :
    (sisterSite d)ᵀ = sisterSite d ∧ (crossSite d)ᵀ = crossSite d := by
  simp only [sisterSite, crossSite, Matrix.transpose_sum, Matrix.transpose_smul, pair_symmetric,
    and_self]

theorem sister_entry_pos (d : Draw ι) (k l : ι) : 0 < sisterSite d k l := by
  simp only [sisterSite, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  apply selection_positive _ d.probability d.complement
  intro i
  apply selection_positive _ d.probability d.complement
  exact fun j => pair_positive _ _ (sister_time_pos d i j) k l

theorem sister_ceiling (d : Draw ι) (x : ι → ℝ) :
    bilinear (sisterSite d) x x ≤ bilinear (diagonal d.rate.π) x x := by
  let a := bilinear (diagonal d.rate.π) x x
  rw [sister_expansion]
  apply le_trans _ (selection_constant d.γ a).le
  apply selection_bound _ d.probability d.complement
  intro i
  apply le_trans _ (selection_constant d.γ a).le
  apply selection_bound _ d.probability d.complement
  exact fun j => pair_marginal_bound _ _ (sister_time_pos d i j).le x

theorem cross_strict (d : Draw ι) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < bilinear (crossSite d) x x := by
  rw [cross_expansion]
  apply selection_positive _ d.probability d.complement
  exact fun i => pair_strict _ _ x hx

theorem sister_floor (d : Draw ι) (x : ι → ℝ) :
    bilinear (pairSite d.rate d.tail) x x + d.γ ^ 2 *
      (bilinear (pairSite d.rate (outgroupTime d true)) x x -
        bilinear (pairSite d.rate d.tail) x x) ≤ bilinear (sisterSite d) x x := by
  let t (i j : Bool) := if i ∧ j then outgroupTime d true else d.tail
  have hle (i j : Bool) : sisterTime d i j ≤ t i j := by
    cases i <;> cases j <;> simp [sisterTime,t,min_le_iff]
  let z (i j : Bool) := bilinear (pairSite d.rate (t i j)) x x
  rw [sister_expansion]
  apply le_trans (b := ∑ i, choice d.γ i * ∑ j, choice d.γ j * z i j)
  · apply le_of_eq
    simp [z,t,choice]
    ring
  · apply selection_bound _ d.probability d.complement
    intro i
    apply selection_bound _ d.probability d.complement
    exact fun j => pair_monotone _ _ _ (hle i j) x

theorem cross_formula (d : Draw ι) (x y : ι → ℝ) :
    bilinear (crossSite d) x y = bilinear (pairSite d.rate d.tail) x y + d.γ *
      (bilinear (pairSite d.rate (outgroupTime d true)) x y -
        bilinear (pairSite d.rate d.tail) x y) := by
  rw [cross_expansion, Fintype.sum_bool]
  simp only [choice,outgroupTime,↓reduceIte,Bool.false_eq_true]
  ring

omit [DecidableEq ι] in
theorem quadratic_expand (A : Mat ι) (hA : Aᵀ = A) (x y : ι → ℝ) (a : ℝ) :
    bilinear A (a • x + y) (a • x + y) =
      a ^ 2 * bilinear A x x + 2 * a * bilinear A x y + bilinear A y y := by
  have he : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    simpa only [hA] using Matrix.dotProduct_transpose_mulVec A y x
  simp only [bilinear, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, he]
  ring

/-- The common ancestral population gives a positive lower bound
whenever the test vectors do not sum to zero. -/
theorem conditional_floor (d : Draw ι) (x y : ι → ℝ) :
    bilinear (pairSite d.rate d.tail) (x + y) (x + y) ≤
      blockForm (sisterSite d) (crossSite d) (diagonal d.rate.π) x y := by
  have hg := quadratic_expand _ (pair_symmetric d.rate d.tail) x y 1
  rw [one_smul] at hg
  have h₁ := pair_monotone d.rate (outgroupTime d true) d.tail
    (min_le_right d.shared d.tail) (d.γ • x + y)
  rw [quadratic_expand _ (pair_symmetric _ _),quadratic_expand _ (pair_symmetric _ _)] at h₁
  have h₂ := pair_marginal_bound d.rate _ (outgroup_time_pos d true).le y
  unfold blockForm
  rw [cross_formula]
  linarith only [hg,h₁,h₂,sister_floor d x]

theorem conditional_block_nonneg (d : Draw ι) (x y : ι → ℝ) :
    0 ≤ blockForm (sisterSite d) (crossSite d) (diagonal d.rate.π) x y := by
  apply le_trans _ (conditional_floor d x y)
  by_cases h : x + y = 0
  · simp [h,bilinear]
  · exact (pair_strict _ _ _ h).le

theorem conditional_block_strict (d : Draw ι) (x y : ι → ℝ) (h : x + y ≠ 0) :
    0 < blockForm (sisterSite d) (crossSite d) (diagonal d.rate.π) x y :=
  lt_of_lt_of_le (pair_strict _ _ _ h) (conditional_floor d x y)

end

end LogDetBound
