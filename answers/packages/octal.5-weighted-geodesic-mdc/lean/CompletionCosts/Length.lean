module
public import CompletionCosts.Model

@[expose] public noncomputable section

namespace CompletionCosts

open Finset

private lemma decomposeSum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (f : ι → ℝ) :
    (∑ i, f i) = (∑ i ∈ E, f i) + ∑ i ∈ univ \ E, f i := by
  simp

private lemma budget {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u : ι → ℝ) (positive : E.Nonempty) :
    (∑ i, redistributed E u i) = ∑ i, u i := by
  have hp : (E.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr positive).ne'
  rw [decomposeSum E (redistributed E u), decomposeSum E u]
  have outside : (∑ i ∈ univ \ E, redistributed E u i) = 0 :=
    sum_eq_zero fun i hi => ite_eq_right (mem_sdiff.mp hi).2
  rw [outside, add_zero]
  calc
    _ = ∑ i ∈ E, (u i + (∑ j ∈ univ \ E, u j) / (E.card : ℝ)) :=
        sum_congr rfl fun i hi => ite_eq_left hi
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hp]

theorem normalizedResidual {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u z : ι → ℝ) (positive : E.Nonempty)
    (offE : ∀ i, i ∉ E → z i = 0) (total : (∑ i, z i) = ∑ i, u i) :
    let v := redistributed E u
    (∑ i, (u i - z i)^2) = (∑ i, (u i - v i)^2) + ∑ i, (z i - v i)^2 := by
  intro v
  let a := (∑ j ∈ univ \ E, u j) / (E.card : ℝ)
  have zero : (∑ i, (z i - v i)) = 0 := by
    rw [sum_sub_distrib, total, budget E u positive, sub_self]
  calc
    _ = ∑ i, ((u i - v i)^2 + (z i - v i)^2 + (2*a) * (z i - v i)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ E
      · have hv : v i = u i + a := ite_eq_left hi
        rw [hv]
        ring
      · have hv : v i = 0 := ite_eq_right hi
        rw [hv, offE i hi]
        ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, zero, mul_zero, add_zero]

theorem normalizedOptimal {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u : ι → ℝ) (positive : E.Nonempty) (nonneg : ∀ i, 0 ≤ u i) :
    let D := ∑ i ∈ Finset.univ \ E, u i
    let v := redistributed E u
    (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = ∑ i, u i ∧
    (∑ i, (u i - v i)^2) = (∑ i ∈ Finset.univ \ E, (u i)^2) + D^2/(E.card : ℝ) ∧
    (∑ i, |u i - v i|) = 2*D ∧
    ∀ z : ι → ℝ, (∀ i, i ∉ E → z i = 0) → (∀ i, 0 ≤ z i) →
      (∑ i, z i) = (∑ i, u i) →
      (∑ i, (u i - v i)^2) ≤ (∑ i, (u i - z i)^2) ∧
      (∑ i, |u i - v i|) ≤ (∑ i, |u i - z i|) := by
  intro D v
  let a := D / (E.card : ℝ)
  have hp : 0 < (E.card : ℝ) := by exact_mod_cast card_pos.mpr positive
  have hd : 0 ≤ D := sum_nonneg fun i _ => nonneg i
  have ha : 0 ≤ a := div_nonneg hd hp.le
  have inside (i : ι) (hi : i ∈ E) : v i = u i + a := ite_eq_left hi
  have outside (i : ι) (hi : i ∉ E) : v i = 0 := ite_eq_right hi
  have value (i : ι) (hi : i ∈ E) : |u i - v i| = a := by
    rw [inside i hi, show u i - (u i + a) = -a by ring, abs_neg, abs_of_nonneg ha]
  have balance : (∑ i, v i) = ∑ i, u i := budget E u positive
  refine ⟨?_, balance, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ E
    · rw [inside i hi]
      exact add_nonneg (nonneg _) ha
    · exact (outside i hi).ge
  · rw [decomposeSum E]
    have h1 : (∑ i ∈ E, (u i - v i)^2) = ∑ _i ∈ E, a^2 := by
      apply sum_congr rfl
      intro i hi
      rw [inside i hi]
      ring
    have h2 : (∑ i ∈ univ \ E, (u i - v i)^2) = ∑ i ∈ univ \ E, (u i)^2 := by
      apply sum_congr rfl
      intro i hi
      rw [outside i (mem_sdiff.mp hi).2, sub_zero]
    rw [h1, h2, add_comm, sum_const, nsmul_eq_mul]
    congr 1
    unfold a
    field_simp
  · rw [decomposeSum E]
    have h1 : (∑ i ∈ E, |u i - v i|) = ∑ _i ∈ E, a := sum_congr rfl value
    have h2 : (∑ i ∈ univ \ E, |u i - v i|) = D := by
      apply sum_congr rfl
      intro i hi
      rw [outside i (mem_sdiff.mp hi).2, sub_zero, abs_of_nonneg (nonneg i)]
    rw [h1, h2, sum_const, nsmul_eq_mul, two_mul]
    exact congrArg (· + D) (mul_div_cancel₀ _ hp.ne')
  · intro z offE _ total
    constructor
    · rw [normalizedResidual E u z positive offE total]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    · have bound (i : ι) : |u i - v i| + (z i - v i) ≤ |u i - z i| := by
        by_cases h : i ∈ E
        · rw [value i h, inside i h]
          linarith [neg_le_abs (u i - z i)]
        · rw [outside i h, offE i h, sub_zero, sub_zero, add_zero]
      have b := sum_le_sum (s := univ) (fun i _ => bound i)
      rwa [sum_add_distrib, sum_sub_distrib, total, balance, sub_self, add_zero] at b

theorem normalizedUnique {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E : Finset ι) (u z : ι → ℝ) (positive : E.Nonempty)
    (offE : ∀ i, i ∉ E → z i = 0) (total : (∑ i, z i) = ∑ i, u i)
    (optimal : (∑ i, (u i - z i)^2) ≤ ∑ i, (u i - redistributed E u i)^2) :
    z = redistributed E u := by
  rw [normalizedResidual E u z positive offE total] at optimal
  have b : (∑ i, (z i - redistributed E u i)^2) = 0 :=
    le_antisymm (by linarith only [optimal])
      (sum_nonneg fun _ _ => sq_nonneg _)
  funext i
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp b i (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)

theorem normalizedPositive {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E R : Finset ι) (u : ι → ℝ) (same : E.card = R.card)
    (nonneg : ∀ i, 0 ≤ u i) (support : ∀ i ∈ R, 0 < u i) :
    ∀ i ∈ E, 0 < redistributed E u i := by
  intro i hi
  unfold redistributed
  rw [ite_eq_left hi]
  by_cases h : R ⊆ E
  · have eq := eq_of_subset_of_card_le h same.le
    exact add_pos_of_pos_of_nonneg (support i (eq.ge hi))
      (div_nonneg (sum_nonneg fun _ _ => nonneg _) (Nat.cast_nonneg _))
  obtain ⟨j, hj, miss⟩ := not_subset.mp h
  have pos : 0 < (E.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
  have cost : 0 < ∑ j ∈ univ \ E, u j :=
    (support j hj).trans_le (single_le_sum (fun j _ => nonneg j)
      (mem_sdiff.mpr ⟨mem_univ _, miss⟩))
  exact add_pos_of_nonneg_of_pos (nonneg i) (div_pos cost pos)

private lemma omittedSum {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E A : Finset ι) (f : ι → ℝ) (nonneg : ∀ i, 0 ≤ f i)
    (retain : ∀ i ∈ A, 0 < f i → i ∈ E) :
    (∑ i ∈ univ \ E, f i) ≤ ∑ i ∈ univ \ A, f i := by
  let B := (univ \ E).filter fun i => 0 < f i
  have sub : B ⊆ univ \ A := by
    intro i hi
    obtain ⟨h, pos⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _, fun inc => (mem_sdiff.mp h).2 (retain i inc pos)⟩
  have eq : (∑ i ∈ B, f i) = ∑ i ∈ univ \ E, f i := by
    apply sum_subset (filter_subset _ _)
    intro i hi out
    exact le_antisymm (le_of_not_gt fun h => out (mem_filter.mpr ⟨hi, h⟩)) (nonneg i)
  rw [← eq]
  exact sum_le_sum_of_subset_of_nonneg sub fun i _ _ => nonneg i

theorem normalizedGlobal {ι : Type*} [DecidableEq ι] [Fintype ι]
    (E A : Finset ι) (u z : ι → ℝ)
    (positive : E.Nonempty) (same : E.card = A.card) (nonneg : ∀ i, 0 ≤ u i)
    (retain : ∀ i ∈ A, 0 < u i → i ∈ E)
    (offA : ∀ i, i ∉ A → z i = 0) (feasible : ∀ i, 0 ≤ z i)
    (total : (∑ i, z i) = ∑ i, u i) :
    let v := redistributed E u
    (∑ i, (u i - v i)^2) ≤ (∑ i, (u i - z i)^2) ∧
    (∑ i, |u i - v i|) ≤ (∑ i, |u i - z i|) := by
  have posA := card_pos.mp (same ▸ card_pos.mpr positive : 0 < A.card)
  obtain ⟨_, _, E₂, E₁, _⟩ := normalizedOptimal E u positive nonneg
  obtain ⟨_, _, A₂, A₁, opt⟩ := normalizedOptimal A u posA nonneg
  obtain ⟨h₂, h₁⟩ := opt z offA feasible total
  have linear := omittedSum E A u nonneg retain
  have quadratic := omittedSum E A (fun i => (u i)^2) (fun i => sq_nonneg _) (by
    intro i hi h
    apply retain i hi
    exact (nonneg i).lt_of_ne (fun e => by rw [← e] at h; norm_num at h))
  refine ⟨le_trans ?_ h₂, le_trans ?_ h₁⟩
  · rw [E₂, A₂, same]
    exact add_le_add quadratic (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun i _ => nonneg i) linear _) (Nat.cast_nonneg _))
  · rw [E₁, A₁]
    exact mul_le_mul_of_nonneg_left linear (by norm_num)

end CompletionCosts
