import NonlinearRarefaction.Defs

noncomputable section
open scoped BigOperators

namespace NonlinearRarefaction

variable {α : Type}

/-- Paper Lemma 1: the represented individuals are exactly the sum of tip abundances. -/
theorem card_obs (t : NonlinearRarefaction.Tree α) : Fintype.card (Obs t) = population t := by
  induction t with
  | tip a n => exact Fintype.card_fin n
  | fork a l r ihl ihr =>
      change Fintype.card (Obs l ⊕ Obs r) = population l + population r
      rw [Fintype.card_sum, ihl, ihr]

/-- Paper Lemma 1: uniform sampling has the ordinary binomial denominator. -/
theorem card_samples (t : NonlinearRarefaction.Tree α) (m : ℕ) : (samples t m).card = (population t).choose m := by
  simp [samples, Finset.card_powersetCard, card_obs]

theorem samples_nonempty (t : NonlinearRarefaction.Tree α) {m : ℕ} (hm : m ≤ population t) :
    (samples t m).Nonempty := by
  rw [← Finset.card_pos, card_samples]
  exact Nat.choose_pos hm

/-- The genuine subset split, rather than an independence assumption. -/
theorem subset_split {β γ : Type*} (S : Finset (β ⊕ γ)) :
    S.toLeft.disjSum S.toRight = S ∧ S.toLeft.card + S.toRight.card = S.card := by
  exact ⟨Finset.toLeft_disjSum_toRight, Finset.card_toLeft_add_card_toRight⟩

/-- A finite convolution identity for arbitrary count maps and weights. -/
theorem count_convolution {β γ : Type*} [Fintype β] [Fintype γ]
    (a : β → ℕ) (b : γ → ℕ) (f : β → ℝ) (g : γ → ℝ) (m : ℕ) :
    (∑ p : β × γ, if a p.1 + b p.2 = m then f p.1 * g p.2 else 0) =
      ∑ i ∈ Finset.range (m + 1),
        (∑ x : β, if a x = i then f x else 0) *
        (∑ y : γ, if b y = m - i then g y else 0) := by
  classical
  have pointwise (x : β) (y : γ) :
      (if a x + b y = m then f x * g y else 0) =
        ∑ i ∈ Finset.range (m + 1),
          (if a x = i then f x else 0) * (if b y = m - i then g y else 0) := by
    by_cases ha : a x ≤ m
    · symm
      rw [Finset.sum_eq_single (a x)]
      · by_cases hab : a x + b y = m
        · have hb : b y = m - a x := by omega
          simp only [if_pos hab, if_pos hb, if_true]
        · have hb : b y ≠ m - a x := by omega
          simp [hab, hb]
      · intro i hi hne
        simp [Ne.symm hne]
      · intro hn
        exact (hn (Finset.mem_range.mpr (by omega))).elim
    · have hab : a x + b y ≠ m := by omega
      rw [if_neg hab]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      have hai : a x ≠ i := by omega
      simp [hai]
  rw [Fintype.sum_prod_type]
  simp_rw [pointwise]
  calc
    (∑ x : β, ∑ y : γ, ∑ i ∈ Finset.range (m + 1),
        (if a x = i then f x else 0) * (if b y = m - i then g y else 0)) =
      ∑ x : β, ∑ i ∈ Finset.range (m + 1), ∑ y : γ,
        (if a x = i then f x else 0) * (if b y = m - i then g y else 0) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_comm]
    _ = ∑ i ∈ Finset.range (m + 1), ∑ x : β, ∑ y : γ,
        (if a x = i then f x else 0) * (if b y = m - i then g y else 0) := by
          rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]

/-- Paper Lemma 2, tip case: selecting k individuals at one tip has binomial multiplicity. -/
theorem subsetSum_tip (f : α → ℕ → ℝ) (a : α) (n m : ℕ) :
    subsetSum f (.tip a n) m = (n.choose m : ℝ) * f a m := by
  classical
  unfold subsetSum
  change (∑ S : Finset (Fin n), if S.card = m then f a S.card else 0) = _
  have hterm (S : Finset (Fin n)) :
      (if S.card = m then f a S.card else 0) = (if S.card = m then f a m else 0) := by
    split_ifs with h
    · rw [h]
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  simp [Finset.univ_filter_card_eq, Finset.card_powersetCard]

/-- Paper Lemma 2, internal case: pair disjoint selected subsets and then sum by their sizes. -/
theorem subsetSum_fork (f : α → ℕ → ℝ) (a : α) (l r : NonlinearRarefaction.Tree α) (m : ℕ) :
    subsetSum f (.fork a l r) m =
      f a m * ∑ i ∈ Finset.range (m + 1), subsetSum f l i * subsetSum f r (m - i) := by
  classical
  let e : Finset (Obs l ⊕ Obs r) ≃ (Finset (Obs l) × Finset (Obs r)) :=
    Finset.sumEquiv.toEquiv
  have hreindex : subsetSum f (.fork a l r) m =
      ∑ p : Finset (Obs l) × Finset (Obs r),
        if p.1.card + p.2.card = m then
          f a m * (weight f l p.1 * weight f r p.2) else 0 := by
    unfold subsetSum
    apply Fintype.sum_equiv e
    intro S
    change (if S.card = m then f a S.card * weight f l S.toLeft * weight f r S.toRight else 0) =
      (if S.toLeft.card + S.toRight.card = m then
        f a m * (weight f l S.toLeft * weight f r S.toRight) else 0)
    rw [Finset.card_toLeft_add_card_toRight]
    by_cases h : S.card = m
    · simp [h, mul_assoc]
    · simp [h]
  rw [hreindex]
  calc
    (∑ p : Finset (Obs l) × Finset (Obs r), if p.1.card + p.2.card = m then
        f a m * (weight f l p.1 * weight f r p.2) else 0) =
      f a m * ∑ p : Finset (Obs l) × Finset (Obs r),
        if p.1.card + p.2.card = m then weight f l p.1 * weight f r p.2 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p hp
          split_ifs <;> simp
    _ = _ := by
      rw [count_convolution Finset.card Finset.card (weight f l) (weight f r) m]
      rfl

/-- Paper Theorem 3: the tabular recurrence sums the product score over actual selected subsets. -/
theorem dp_correct (f : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    dp f t m = ∑ S ∈ samples t m, weight f t S := by
  classical
  have h : ∀ m, dp f t m = subsetSum f t m := by
    induction t with
    | tip a n => intro m; exact (subsetSum_tip f a n m).symm
    | fork a l r ihl ihr =>
      intro m
      rw [dp, subsetSum_fork]
      simp_rw [ihl, ihr]
  rw [h m]
  unfold subsetSum
  rw [← Finset.sum_filter]
  congr 1
  exact Finset.univ_filter_card_eq (Obs t) m

/-- Paper Theorem 3, average form. The denominator is derived from uniform subsets. -/
theorem average_product (f : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    average (samples t m) (weight f t) = dp f t m / (population t).choose m := by
  rw [average, ← dp_correct, card_samples]

/-- Paper Lemma 4: a clock tree has sample-independent mean lineage length. -/
theorem clock_lineage (ell : α → ℝ) (t : NonlinearRarefaction.Tree α) (T : ℝ) (h : Clock ell t T)
    (S : Finset (Obs t)) :
    score (fun a k => ell a * (k : ℝ)) t S = T * (S.card : ℝ) := by
  induction t generalizing T with
  | tip a n => simp only [Clock] at h; simp [score, h]
  | fork a l r ihl ihr =>
    change Clock ell l (T - ell a) ∧ Clock ell r (T - ell a) at h
    rw [score, ihl _ h.1, ihr _ h.2]
    have hc : (S.toLeft.card : ℝ) + (S.toRight.card : ℝ) = S.card := by
      exact_mod_cast Finset.card_toLeft_add_card_toRight (u := S)
    linear_combination (T - ell a) * hc

/-- Paper Proposition 8: an arithmetic-operation bound for count arrays, not bit complexity. -/
theorem operation_bound (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    operationBudget m t ≤ 4 * nodeCount t * (m + 1) ^ 2 := by
  induction t with
  | tip a n => simp [operationBudget, nodeCount]; nlinarith
  | fork a l r ihl ihr =>
    simp only [operationBudget, nodeCount]
    nlinarith

end NonlinearRarefaction
