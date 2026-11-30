import Multilocus.Finite

namespace Multilocus

local attribute [instance] Classical.propDecidable

open scoped BigOperators

theorem prod_sub_lipschitz {I : Type*} (s : Finset I) (a b : I → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have has : ∀ j ∈ s, |a j| ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hbs : ∀ j ∈ s, |b j| ≤ 1 := fun j hj => hb j (Finset.mem_insert_of_mem hj)
      have hpb : |∏ j ∈ s, b j| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) hbs
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        |a i * (∏ j ∈ s, a j) - b i * ∏ j ∈ s, b j|
          = |a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) +
              (a i - b i) * ∏ j ∈ s, b j| := by congr 1; ring
        _ ≤ |a i| * |(∏ j ∈ s, a j) - ∏ j ∈ s, b j| +
              |a i - b i| * |∏ j ∈ s, b j| := by
            simpa only [abs_mul] using abs_add_le
              (a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j))
              ((a i - b i) * ∏ j ∈ s, b j)
        _ ≤ 1 * (∑ j ∈ s, |a j - b j|) + |a i - b i| * 1 := by
            exact add_le_add
              (mul_le_mul (ha i (Finset.mem_insert_self _ _)) (ih has hbs)
                (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_left hpb (abs_nonneg _))
        _ = |a i - b i| + ∑ j ∈ s, |a j - b j| := by ring

theorem det_lipschitz {I : Type*} [Fintype I] [DecidableEq I]
    (M N : Matrix I I ℝ) (d : ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) (hN : ∀ i j, |N i j| ≤ 1)
    (hMN : ∀ i j, |M i j - N i j| ≤ d) :
    |M.det - N.det| ≤ detConstant I * d := by
  classical
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  calc
    |∑ σ : Equiv.Perm I, (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i -
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, N (σ i) i)|
      ≤ ∑ σ : Equiv.Perm I, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i -
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, N (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm I, (Fintype.card I : ℝ) * d := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        exact_mod_cast Equiv.Perm.sign_abs σ
      rw [← mul_sub, abs_mul, hsign, one_mul]
      calc
        |(∏ i, M (σ i) i) - ∏ i, N (σ i) i|
          ≤ ∑ i, |M (σ i) i - N (σ i) i| :=
              prod_sub_lipschitz Finset.univ _ _ (fun i _ => hM _ _) (fun i _ => hN _ _)
        _ ≤ ∑ _i : I, d := Finset.sum_le_sum (fun i _ => hMN _ _)
        _ = (Fintype.card I : ℝ) * d := by simp
    _ = detConstant I * d := by simp [detConstant, mul_assoc]

theorem event_probability_bounds {A : Type*} [Fintype A]
    (p : Law A) (s : Finset A) : 0 ≤ ∑ a ∈ s, p.mass a ∧ (∑ a ∈ s, p.mass a) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun a _ => p.nonneg a)
  · rw [← p.total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun a _ _ => p.nonneg a)

theorem event_difference_le_l1 {A : Type*} [Fintype A]
    (p q : Law A) (s : Finset A) : |(∑ a ∈ s, p.mass a) - ∑ a ∈ s, q.mass a| ≤ l1 p q := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun a _ _ => abs_nonneg _))

theorem symmetry_separation {A : Type*} [Fintype A]
    (p q : Law A) (s t : Finset A)
    (hq : (∑ a ∈ s, q.mass a) = ∑ a ∈ t, q.mass a) :
    |(∑ a ∈ s, p.mass a) - ∑ a ∈ t, p.mass a| ≤ l1 p q := by
  classical
  let c := fun a => (if a ∈ s then (1 : ℝ) else 0) - (if a ∈ t then (1 : ℝ) else 0)
  have hc : ∀ a, |c a| ≤ 1 := by
    intro a
    dsimp [c]
    split_ifs <;> norm_num
  have heq : (∑ a, c a * (p.mass a - q.mass a)) =
      (∑ a ∈ s, p.mass a) - ∑ a ∈ t, p.mass a := by
    have h : (∑ a, c a * (p.mass a - q.mass a)) =
        (∑ a, if a ∈ s then p.mass a - q.mass a else 0) -
        ∑ a, if a ∈ t then p.mass a - q.mass a else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      dsimp [c]
      split_ifs <;> ring
    rw [h, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib]
    linarith [hq]
  rw [← heq]
  calc
    |∑ a, c a * (p.mass a - q.mass a)| ≤ ∑ a, |c a * (p.mass a - q.mass a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ l1 p q := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hc a) (abs_nonneg _)).trans_eq (one_mul _)

theorem determinant_separation {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events : I → I → Finset A)
    (hq : (eventMatrix q events).det = 0) :
    |(eventMatrix p events).det| ≤ detConstant I * l1 p q := by
  have h := det_lipschitz (eventMatrix p events) (eventMatrix q events) (l1 p q)
    (fun i j => by
      have h := event_probability_bounds p (events i j)
      simpa [eventMatrix, abs_of_nonneg h.1] using h.2)
    (fun i j => by
      have h := event_probability_bounds q (events i j)
      simpa [eventMatrix, abs_of_nonneg h.1] using h.2)
    (fun i j => event_difference_le_l1 p q (events i j))
  simpa [hq] using h

theorem rank_deficient_det_zero {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (h : M.rank < Fintype.card I) : M.det = 0 := by
  by_contra hd
  have hfull := Matrix.rank_of_det_ne_zero hd
  omega

theorem determinant_gap {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events : I → I → Finset A) {δ : ℝ}
    (hc : 0 < detConstant I) (hd : δ * detConstant I ≤ |(eventMatrix p events).det|)
    (hq : (eventMatrix q events).rank < Fintype.card I) : δ ≤ l1 p q := by
  have hsep := determinant_separation p q events (rank_deficient_det_zero _ hq)
  nlinarith

/-- Unequal true pair determinants certify separation from a universal matrix symmetry. -/
theorem symmetry_determinant_separation {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events₁ events₂ : I → I → Finset A)
    (hq : eventMatrix q events₁ = eventMatrix q events₂) :
    |(eventMatrix p events₁).det - (eventMatrix p events₂).det| ≤ detConstant I * l1 p q := by
  apply det_lipschitz _ _ (l1 p q)
  · intro i j
    have h := event_probability_bounds p (events₁ i j)
    simpa [eventMatrix, abs_of_nonneg h.1] using h.2
  · intro i j
    have h := event_probability_bounds p (events₂ i j)
    simpa [eventMatrix, abs_of_nonneg h.1] using h.2
  · intro i j
    have heq := congrArg (fun M : Matrix I I ℝ => M i j) hq
    exact symmetry_separation p q (events₁ i j) (events₂ i j) heq

theorem symmetry_determinant_gap {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (p q : Law A) (events₁ events₂ : I → I → Finset A) {δ : ℝ}
    (hc : 0 < detConstant I)
    (hd : δ * detConstant I ≤ |(eventMatrix p events₁).det - (eventMatrix p events₂).det|)
    (hq : eventMatrix q events₁ = eventMatrix q events₂) : δ ≤ l1 p q := by
  have hsep := symmetry_determinant_separation p q events₁ events₂ hq
  nlinarith

theorem detConstant_eq (I : Type*) [Fintype I] :
    detConstant I = (Fintype.card I : ℝ) * (Fintype.card I).factorial := by
  simp [detConstant, Fintype.card_perm, mul_comm]

/-- A finite family of nonzero certificates has a uniform positive margin. -/
theorem finite_positive_margin {T : Type*} [Fintype T] [Nonempty T]
    (g : T → ℝ) (hg : ∀ t, 0 < g t) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 2 ∧ ∀ t, δ ≤ g t := by
  classical
  obtain ⟨t₀, ht₀⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  refine ⟨min 1 (g t₀), lt_min (by norm_num) (hg t₀), ?_, ?_⟩
  · exact (min_le_left _ _).trans (by norm_num)
  · intro s
    exact (min_le_right _ _).trans (ht₀.2 s (Finset.mem_univ s))

end Multilocus
