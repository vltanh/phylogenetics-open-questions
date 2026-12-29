module

public import StrandFibres.Algebra

@[expose] public section

namespace StrandFibres

open scoped BigOperators
open scoped Topology

variable {ι : Type*} [Fintype ι]

theorem finite_positive_lower_bound (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ f i := by
  classical
  have aux : ∀ s : Finset ι, ∃ m : ℝ, 0 < m ∧ ∀ i ∈ s, m ≤ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a s ha ih =>
      rcases ih with ⟨m, hm, hb⟩
      refine ⟨min m (f a), lt_min hm (hf a), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst i
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hb i hi)
  rcases aux Finset.univ with ⟨m, hm, hb⟩
  exact ⟨m, hm, fun i => hb i (Finset.mem_univ i)⟩

theorem interior_budget_exists (c : Equiv.Perm ι) (M : Model ι)
    (hM : Interior c M) : ∃ m, InteriorBudget M m := by
  rcases hM with ⟨hp, hA, hB, hcA, hcB, hindA, hindB⟩
  rcases finite_positive_lower_bound M.root hp.1 with ⟨m₁, hm₁, hb₁⟩
  rcases finite_positive_lower_bound
      (fun z : ι × ι => M.root z.1 * M.right z.1 z.2)
      (fun z => mul_pos (hp.1 z.1) (hB.1 z.1 z.2)) with ⟨m₂, hm₂, hb₂⟩
  refine ⟨min m₁ m₂, lt_min hm₁ hm₂, ?_, ?_⟩
  · intro i
    exact (min_le_left _ _).trans (hb₁ i)
  · intro i j
    exact (min_le_right _ _).trans (hb₂ (i, j))

theorem probability_le_one {p : ι → ℝ} (hp : Probability p) (i : ι) : p i ≤ 1 := by
  classical
  have h : p i ≤ ∑ j, p j :=
    Finset.single_le_sum (fun j _ => le_of_lt (hp.1 j)) (Finset.mem_univ i)
  simpa only [hp.2] using h

theorem stochastic_le_one {A : Table ι} (hA : Stochastic A) (i j : ι) :
    A i j ≤ 1 := probability_le_one ⟨hA.1 i, hA.2 i⟩ j

omit [Fintype ι] in
theorem numerator_positive (σ : Equiv.Perm ι) (m t : ℝ)
    (ht : SmallParameter m t) (f : ι → ℝ)
    (hlo : ∀ i, m ≤ f i) (hhi : ∀ i, f i ≤ 1) :
    ∀ i, 0 < numerator σ t f i := by
  intro i
  rcases ht with ⟨ht0, htquarter, htm⟩
  have hti : t * f i ≤ t := by
    nlinarith [mul_nonneg (le_of_lt ht0) (sub_nonneg.mpr (hhi i))]
  have htσ : t * f (σ i) ≤ t := by
    nlinarith [mul_nonneg (le_of_lt ht0) (sub_nonneg.mpr (hhi (σ i)))]
  dsimp [numerator, linMix]
  nlinarith [hlo i]

theorem perturb_left_stochastic (σ : Equiv.Perm ι) (t : ℝ) (M : Model ι)
    (hA : Stochastic M.left) (ht0 : 0 < t) (ht1 : t < 1) :
    Stochastic (perturb σ t M).left := by
  constructor
  · intro i j
    dsimp [perturb, mix, linMix]
    exact add_pos (mul_pos (sub_pos.mpr ht1) (hA.1 i j))
      (mul_pos ht0 (hA.1 (σ i) j))
  · intro i
    dsimp [perturb, mix, linMix]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hA.2]
    ring

theorem perturb_right_sum (σ : Equiv.Perm ι) (t : ℝ) (M : Model ι)
    (hB : ∀ i, ∑ j, M.right i j = 1)
    (hn : ∀ i, numerator σ t M.root i ≠ 0) :
    ∀ i, ∑ j, (perturb σ t M).right i j = 1 := by
  intro i
  dsimp [perturb]
  rw [← Finset.sum_div]
  have hnum : (∑ j, numerator σ t (fun r => M.root r * M.right r j) i) =
      numerator σ t M.root i := by
    dsimp [numerator, linMix]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hB]
    ring
  rw [hnum]
  exact div_self (hn i)

omit [Fintype ι] in
theorem perturb_left_symmetric (c σ : Equiv.Perm ι)
    (hcomm : ∀ i, σ (c i) = c (σ i)) (t : ℝ) (M : Model ι)
    (hA : SymmetricUnder c M.left) :
    SymmetricUnder c (perturb σ t M).left := by
  intro i j
  dsimp [perturb, mix, linMix]
  rw [hcomm i, hA i j, hA (σ i) j]

theorem perturb_right_independent (σ : Equiv.Perm ι)
    (hσ : Function.Involutive σ) (t : ℝ) (M : Model ι)
    (hdet : (1 - t) ^ 2 - (-t) ^ 2 ≠ 0)
    (hp : ∀ i, M.root i ≠ 0)
    (hn : ∀ i, numerator σ t M.root i ≠ 0)
    (hB : RowIndependent M.right) :
    RowIndependent (perturb σ t M).right := by
  have h₁ := rowScale_independent hB M.root hp
  have h₂ := mixedRows_independent σ hσ (1 - t) (-t) hdet h₁
  have h₃ := rowScale_independent h₂
    (fun i => (numerator σ t M.root i)⁻¹) (fun i => inv_ne_zero (hn i))
  have hright : (perturb σ t M).right =
      rowScale (fun i => (numerator σ t M.root i)⁻¹)
        (mixedRows σ (1 - t) (-t) (rowScale M.root M.right)) := by
    funext i j
    simp only [perturb, rowScale, mixedRows, numerator, div_eq_mul_inv, mul_comm]
  rw [hright]
  exact h₃


/-- `thm:interior` The small interval preserves the interior model and the joint table. -/
theorem perturb_interior (c σ : Equiv.Perm ι)
    (hσ : Function.Involutive σ) (hcomm : ∀ i, σ (c i) = c (σ i))
    (M : Model ι) (hM : Interior c M) (hcompat : RatioCompatible c σ M.root)
    (m t : ℝ) (hb : InteriorBudget M m) (ht : SmallParameter m t) :
    Interior c (perturb σ t M) ∧
      ∀ j k, observation (perturb σ t M) j k = observation M j k := by
  rcases hM with ⟨hp, hA, hB, hcA, hcB, hindA, hindB⟩
  have hnp := numerator_positive σ m t ht M.root hb.2.1 (probability_le_one hp)
  have hn : ∀ i, numerator σ t M.root i ≠ 0 := fun i => ne_of_gt (hnp i)
  have hweights : ∀ i j, M.root i * M.right i j ≤ 1 := by
    intro i j
    calc
      M.root i * M.right i j ≤ 1 * 1 :=
        mul_le_mul (probability_le_one hp i) (stochastic_le_one hB i j)
          (le_of_lt (hB.1 i j)) (by norm_num)
      _ = 1 := by ring
  have hnumB : ∀ i j,
      0 < numerator σ t (fun r => M.root r * M.right r j) i := by
    intro i j
    exact numerator_positive σ m t ht _ (fun r => hb.2.2 r j)
      (fun r => hweights r j) i
  have hdpos : 0 < 1 - 2 * t := by linarith [ht.2.1]
  have hd : 1 - 2 * t ≠ 0 := ne_of_gt hdpos
  have hdetA : (1 - t) ^ 2 - t ^ 2 ≠ 0 := by nlinarith [ht.2.1]
  have hdetB : (1 - t) ^ 2 - (-t) ^ 2 ≠ 0 := by nlinarith [ht.2.1]
  refine ⟨?_, observation_invariant σ hσ t M hd hn⟩
  refine ⟨?_, perturb_left_stochastic σ t M hA ht.1 (by linarith [ht.2.1]),
    ?_, perturb_left_symmetric c σ hcomm t M hcA,
    perturb_right_symmetric c σ hcomm t M hcB hcompat hn,
    mixedRows_independent σ hσ (1 - t) t hdetA hindA,
    perturb_right_independent σ hσ t M hdetB
      (fun i => ne_of_gt (hp.1 i)) hn hindB⟩
  · refine ⟨?_, unmix_sum σ t hd M.root hp.2⟩
    intro i
    exact div_pos (hnp i) hdpos
  · refine ⟨?_, perturb_right_sum σ t M hB.2 hn⟩
    intro i j
    exact div_pos (hnumB i j) (hnp i)

theorem small_parameter_exists (m η : ℝ) (hm : 0 < m) (hη : 0 < η) :
    ∃ t, SmallParameter m t ∧ t < η := by
  let t : ℝ := min (1 / 8) (min (m / 8) (η / 2))
  have ht : 0 < t := by dsimp [t]; positivity
  have h₁ : t ≤ 1 / 8 := min_le_left _ _
  have h₂ : t ≤ m / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : t ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨t, ⟨ht, by linarith, by linarith⟩, by linarith⟩

omit [Fintype ι] in
/-- `thm:limit` Each perturbed coordinate converges to its original value. -/
theorem perturb_tendsto (σ : Equiv.Perm ι) (M : Model ι)
    (hp : ∀ i, M.root i ≠ 0) :
    (∀ i, Filter.Tendsto (fun t : ℝ => (perturb σ t M).root i)
      (𝓝 0) (𝓝 (M.root i))) ∧
    (∀ i j, Filter.Tendsto (fun t : ℝ => (perturb σ t M).left i j)
      (𝓝 0) (𝓝 (M.left i j))) ∧
    (∀ i j, Filter.Tendsto (fun t : ℝ => (perturb σ t M).right i j)
      (𝓝 0) (𝓝 (M.right i j))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hn : ContinuousAt
        (fun t : ℝ => (1 - t) * M.root i + (-t) * M.root (σ i)) 0 := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => 1 - 2 * t) 0 := by fun_prop
    have h : ContinuousAt
        (fun t : ℝ => ((1 - t) * M.root i + (-t) * M.root (σ i)) / (1 - 2 * t)) 0 :=
      hn.div hd (by norm_num)
    simpa only [perturb, unmix, numerator, linMix, sub_zero, mul_zero,
      neg_zero, zero_mul, one_mul, add_zero, div_one] using h.tendsto
  · intro i j
    have h : ContinuousAt
        (fun t : ℝ => (1 - t) * M.left i j + t * M.left (σ i) j) 0 := by fun_prop
    simpa only [perturb, mix, linMix, sub_zero, zero_mul, one_mul, add_zero]
      using h.tendsto
  · intro i j
    have hn : ContinuousAt (fun t : ℝ =>
        (1 - t) * (M.root i * M.right i j) +
          (-t) * (M.root (σ i) * M.right (σ i) j)) 0 := by fun_prop
    have hd : ContinuousAt
        (fun t : ℝ => (1 - t) * M.root i + (-t) * M.root (σ i)) 0 := by fun_prop
    have hden : (1 - (0 : ℝ)) * M.root i + (-(0 : ℝ)) * M.root (σ i) ≠ 0 := by
      simpa using hp i
    have h : ContinuousAt (fun t : ℝ =>
        ((1 - t) * (M.root i * M.right i j) +
          (-t) * (M.root (σ i) * M.right (σ i) j)) /
        ((1 - t) * M.root i + (-t) * M.root (σ i))) 0 := hn.div hd hden
    simpa [perturb, numerator, linMix, hp i] using h.tendsto

end StrandFibres
