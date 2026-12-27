import TN93Mixture.Kernel

noncomputable section
open scoped BigOperators

namespace TN93Mixture

theorem sum_product (w : Leaf → State → ℝ) :
    (∑ p : Pattern, product w p) =
      (∑ s : State, w 0 s) * (∑ s : State, w 1 s) *
      (∑ s : State, w 2 s) * (∑ s : State, w 3 s) := by
  simp only [product, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

theorem expectation_factor (π : State → ℝ) (e : Leaf → Edge) (b : Edge)
    (q : Quartet) (w : Leaf → State → ℝ) :
    expectation (quartetProbability π e b q) w =
      ∑ i : State, ∑ j : State, π i * kernel π b i j *
        (act π (e 0) (w 0) (parent q i j 0) *
         act π (e 1) (w 1) (parent q i j 1) *
         act π (e 2) (w 2) (parent q i j 2) *
         act π (e 3) (w 3) (parent q i j 3)) := by
  unfold expectation quartetProbability
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    (∑ p : Pattern,
        π i * kernel π b i j * product (fun l => kernel π (e l) (parent q i j l)) p *
          product w p) =
        π i * kernel π b i j *
          ∑ p : Pattern, product (fun l s => kernel π (e l) (parent q i j l) s * w l s) p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      dsimp [product]
      ring
    _ = _ := by rw [sum_product]; rfl

theorem acted_contrasts {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (q t : Quartet) (i j : State) :
    act π (e 0) (contrasts π t 0) (parent q i j 0) *
      act π (e 1) (contrasts π t 1) (parent q i j 1) *
      act π (e 2) (contrasts π t 2) (parent q i j 2) *
      act π (e 3) (contrasts π t 3) (parent q i j 3) =
      if q = t then pendantFactor e q * (u π i) ^ 2 * (v π j) ^ 2 else 0 := by
  fin_cases q <;> fin_cases t <;>
    norm_num [parent, contrasts, pendantFactor, eigen_u hπ, eigen_v hπ]
  all_goals first
    | (ring; done)
    | (rcases mul_eq_zero.mp (disjoint_uv π i) with h | h <;> simp [h])

theorem quartet_score_exact {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q t : Quartet) :
    score π (quartetProbability π e b q) t =
      if q = t then resolvingFactor π e b q else 0 := by
  rw [score, expectation_factor]
  simp_rw [acted_contrasts hπ]
  by_cases h : q = t
  · simp only [h, if_true]
    calc
      (∑ i : State, ∑ j : State, π i * kernel π b i j *
          (pendantFactor e t * (u π i) ^ 2 * (v π j) ^ 2)) =
          pendantFactor e t *
            ∑ i : State, ∑ j : State, π i * kernel π b i j * (u π i) ^ 2 * (v π j) ^ 2 := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = resolvingFactor π e b t := by rw [internal_moment hπ]; unfold resolvingFactor; ring
  · simp [h]

theorem pendantFactor_pos (e : Leaf → Edge)
    (he : ∀ l, 0 < (e l).r ∧ 0 < (e l).y) (q : Quartet) : 0 < pendantFactor e q := by
  have hr0 := (he 0).1
  have hr1 := (he 1).1
  have hr2 := (he 2).1
  have hr3 := (he 3).1
  have hy1 := (he 1).2
  have hy2 := (he 2).2
  have hy3 := (he 3).2
  fin_cases q <;> norm_num [pendantFactor]
  all_goals positivity

theorem resolvingFactor_pos_of_conditions {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet)
    (hpend : 0 < pendantFactor e q) (hb : b.h < 1) : 0 < resolvingFactor π e b q := by
  have hdiff : 0 < 1 - b.h := by linarith
  exact mul_pos (mul_pos (mul_pos hpend hdiff) (normU_pos hπ)) (normV_pos hπ)

theorem resolvingFactor_pos {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (he : ∀ l, strictEdge π (e l))
    (hb : strictEdge π b) (q : Quartet) : 0 < resolvingFactor π e b q := by
  exact resolvingFactor_pos_of_conditions hπ e b q
    (pendantFactor_pos e (fun l => ⟨(he l).2.2.1, (he l).2.2.2⟩) q) hb.2.1

theorem quartet_probability_nonnegative {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (he : ∀ l, admissible π (e l))
    (hb : admissible π b) (q : Quartet) (p : Pattern) :
    0 ≤ quartetProbability π e b q p := by
  unfold quartetProbability
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  have hprod : 0 ≤ product (fun l => kernel π (e l) (parent q i j l)) p := by
    unfold product
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (kernel_nonnegative hπ (he 0) _ _) (kernel_nonnegative hπ (he 1) _ _))
      (kernel_nonnegative hπ (he 2) _ _)) (kernel_nonnegative hπ (he 3) _ _)
  exact mul_nonneg (mul_nonneg (hπ.1 i).le (kernel_nonnegative hπ hb i j)) hprod

theorem act_one {π : State → ℝ} (hπ : stationary π) (e : Edge) (i : State) :
    act π e (fun _ => 1) i = 1 := by
  simpa [act] using kernel_row_sum hπ e i

theorem quartet_probability_sum_one {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet) :
    (∑ p : Pattern, quartetProbability π e b q p) = 1 := by
  have h := expectation_factor π e b q (fun _ _ => 1)
  simp only [expectation, product, one_mul, mul_one, act_one hπ] at h
  rw [h]
  simp_rw [← Finset.mul_sum, kernel_row_sum hπ, mul_one]
  exact hπ.2

def indicatorWeights (l : Leaf) (s : State) : Leaf → State → ℝ :=
  fun k x => if k = l then (if x = s then 1 else 0) else 1

theorem product_indicator (l : Leaf) (s : State) (p : Pattern) :
    product (indicatorWeights l s) p = if entry p l = s then 1 else 0 := by
  by_cases h : entry p l = s <;> fin_cases l <;> simp_all [product, indicatorWeights, entry]

theorem marginal_expectation (P : Law) (l : Leaf) (s : State) :
    marginal P l s = expectation P (indicatorWeights l s) := by
  simp only [marginal, expectation, product_indicator, mul_ite, mul_one, mul_zero]

theorem act_indicator (π : State → ℝ) (e : Edge) (i s : State) :
    act π e (fun x => if x = s then 1 else 0) i = kernel π e i s := by
  simp [act]

theorem hidden_left {π : State → ℝ} (hπ : stationary π) (b : Edge) (f : State → ℝ) :
    (∑ i : State, ∑ j : State, π i * kernel π b i j * f i) =
      ∑ i : State, π i * f i := by
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, kernel_row_sum hπ, mul_one]

theorem hidden_right {π : State → ℝ} (hπ : stationary π) (b : Edge) (f : State → ℝ) :
    (∑ i : State, ∑ j : State, π i * kernel π b i j * f j) =
      ∑ j : State, π j * f j := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, stationary_kernel hπ]

theorem quartet_leaf_marginal {π : State → ℝ} (hπ : stationary π)
    (e : Leaf → Edge) (b : Edge) (q : Quartet) (l : Leaf) (s : State) :
    marginal (quartetProbability π e b q) l s = π s := by
  have diagonal (l : Leaf) : indicatorWeights l s l = (fun x => if x = s then 1 else 0) := by
    funext x
    simp [indicatorWeights]
  have offDiagonal (k l : Leaf) (h : k ≠ l) : indicatorWeights l s k = fun _ => 1 := by
    funext x
    simp [indicatorWeights, h]
  rw [marginal_expectation, expectation_factor]
  fin_cases q <;> fin_cases l <;>
    norm_num [diagonal, offDiagonal, parent, act_one hπ, act_indicator,
      hidden_left hπ, hidden_right hπ, stationary_kernel hπ]

end TN93Mixture
