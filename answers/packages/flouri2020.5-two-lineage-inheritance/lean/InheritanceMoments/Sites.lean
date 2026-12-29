module

public import InheritanceMoments.SiteDefs

@[expose] public section
namespace InheritanceMoments

noncomputable section

open MeasureTheory ProbabilityTheory

theorem sign_product (a b x : Bool) : signBit a x * signBit b x = signBit (xor a b) x := by
  cases a <;> cases b <;> cases x <;> simp [signBit]

theorem character_product (a b x : DNA) :
    character a x * character b x = character (combine a b) x := by
  unfold character
  rw [mul_mul_mul_comm, sign_product, sign_product]
  rfl

theorem character_identity (x : DNA) : character neutral x = 1 := by
  simp [character, neutral, signBit]

theorem character_sum (k : DNA) :
    ∑ x, character k x = if k = neutral then 4 else 0 := by
  obtain ⟨i,j⟩ := k
  cases i <;> cases j <;> norm_num [Fintype.sum_prod_type, character, signBit, neutral]

theorem character_orthogonal (x y : DNA) :
    ∑ k, character k x * character k y = if x = y then 4 else 0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fintype.sum_prod_type, character, signBit]

theorem substitution_split (t : ℝ) (x y : DNA) :
    substitution t x y = (1 - Real.exp (-t)) / 4 +
      if x = y then Real.exp (-t) else 0 := by
  unfold substitution
  by_cases h : x = y <;> simp [h]
  ring

theorem substitution_stochastic {t : ℝ} (ht : 0 ≤ t) (x : DNA) :
    (∀ y, 0 ≤ substitution t x y) ∧ (∑ y, substitution t x y) = 1 := by
  have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor
  · intro y
    rw [substitution_split]
    split <;> positivity
  · simp_rw [substitution_split]
    rw [Finset.sum_add_distrib]
    norm_num [DNA, Fintype.card_prod]
    ring

theorem substitution_eigen (t : ℝ) (x k : DNA) :
    ∑ y, substitution t x y * character k y =
      Real.exp (-t * active k) * character k x := by
  simp_rw [substitution_split, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, character_sum]
  by_cases h : k = neutral
  · subst k
    simp [active, character_identity]
  · simp [active, h]

theorem active_subadditive (a b : DNA) : active (combine a b) ≤ active a + active b := by
  by_cases ha : a = neutral
  · subst a
    simp [active, combine, neutral]
    exact le_rfl
  by_cases hb : b = neutral
  · subst b
    simp [active, combine, neutral]
    exact le_rfl
  simp only [active, ite_eq_right ha, ite_eq_right hb]
  split <;> norm_num

theorem block_product {J : Type*} [Fintype J] (a b x : J → DNA) :
    pattern a x * pattern b x = pattern (fun i => combine (a i) (b i)) x := by
  simp [pattern, ← Finset.prod_mul_distrib, character_product]

theorem block_loss {J : Type*} [Fintype J] (a b : J → DNA) :
    activeSites (fun i => combine (a i) (b i)) ≤ activeSites a + activeSites b := by
  unfold activeSites
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => active_subadditive _ _

theorem block_eigen {J : Type*} [Fintype J] [DecidableEq J] (t : ℝ) (x k : J → DNA) :
    ∑ y : J → DNA, (∏ i, substitution t (x i) (y i)) * pattern k y =
      Real.exp (-t * activeSites k) * pattern k x := by
  simp only [pattern, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => substitution t (x i) y * character (k i) y)]
  simp_rw [substitution_eigen]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  rfl

theorem uniform_root {J : Type*} [Fintype J] [DecidableEq J] (k : J → DNA) :
    (∑ x, pattern k x) = if ∀ i, k i = neutral then 4 ^ Fintype.card J else 0 := by
  unfold pattern
  rw [← Fintype.prod_sum (fun i x => character (k i) x)]
  simp_rw [character_sum]
  by_cases h : ∀ i, k i = neutral
  · simp [h]
  obtain ⟨j, hj⟩ := not_forall.mp h
  rw [ite_eq_right (show ¬∀ i, k i = neutral from fun h => hj (h j))]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [hj]

theorem block_orthogonal {J : Type*} [Fintype J] [DecidableEq J] (x y : J → DNA) :
    ∑ k, pattern k x * pattern k y = if x = y then 4 ^ Fintype.card J else 0 := by
  simp only [pattern, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i k => character k (x i) * character k (y i))]
  simp_rw [character_orthogonal]
  by_cases h : x = y
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨j, hj⟩ := not_forall.mp (mt funext h)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [hj]

theorem inversion {J : Type*} [Fintype J] [DecidableEq J]
    (P : (J → DNA) → ℝ) (x : J → DNA) :
    (∑ k, transform P k * pattern k x) / 4 ^ Fintype.card J = P x := by
  unfold transform
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, block_orthogonal]
  simp

end

end InheritanceMoments
