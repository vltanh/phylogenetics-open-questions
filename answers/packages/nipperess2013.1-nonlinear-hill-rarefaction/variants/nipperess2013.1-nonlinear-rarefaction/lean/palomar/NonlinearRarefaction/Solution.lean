import NonlinearRarefaction.Main

noncomputable section
open scoped BigOperators
open NonlinearRarefaction
namespace NonlinearRarefactionChallenge
variable {α : Type}

/- Lemma 1. -/
theorem card_obs (t : NonlinearRarefaction.Tree α) : Fintype.card (Obs t) = population t := by
  exact NonlinearRarefaction.card_obs t

/- Lemma 1. -/
theorem card_samples (t : NonlinearRarefaction.Tree α) (m : ℕ) : (samples t m).card = (population t).choose m := by
  exact NonlinearRarefaction.card_samples t m

/- Lemma 1. -/
theorem samples_nonempty (t : NonlinearRarefaction.Tree α) {m : ℕ} (hm : m ≤ population t) :
    (samples t m).Nonempty := by
  exact NonlinearRarefaction.samples_nonempty t hm

/- Lemma 2. -/
theorem subset_split {β γ : Type*} (S : Finset (β ⊕ γ)) :
    S.toLeft.disjSum S.toRight = S ∧ S.toLeft.card + S.toRight.card = S.card := by
  exact NonlinearRarefaction.subset_split S

/- Lemma 2. -/
theorem subsetSum_tip (f : α → ℕ → ℝ) (a : α) (n m : ℕ) :
    subsetSum f (.tip a n) m = (n.choose m : ℝ) * f a m := by
  exact NonlinearRarefaction.subsetSum_tip f a n m

/- Lemma 2. -/
theorem subsetSum_fork (f : α → ℕ → ℝ) (a : α) (l r : NonlinearRarefaction.Tree α) (m : ℕ) :
    subsetSum f (.fork a l r) m =
      f a m * ∑ i ∈ Finset.range (m + 1), subsetSum f l i * subsetSum f r (m - i) := by
  exact NonlinearRarefaction.subsetSum_fork f a l r m

/- Theorem 3. -/
theorem dp_correct (f : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    dp f t m = ∑ S ∈ samples t m, weight f t S := by
  exact NonlinearRarefaction.dp_correct f t m

/- Theorem 3. -/
theorem average_product (f : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    average (samples t m) (weight f t) = dp f t m / (population t).choose m := by
  exact NonlinearRarefaction.average_product f t m

/- Lemma 4. -/
theorem clock_lineage (ell : α → ℝ) (t : NonlinearRarefaction.Tree α) (T : ℝ) (h : Clock ell t T)
    (S : Finset (Obs t)) :
    score (fun a k => ell a * (k : ℝ)) t S = T * (S.card : ℝ) := by
  exact NonlinearRarefaction.clock_lineage ell t T h S

/- Theorem 5. -/
theorem weight_exp_score (g : α → ℕ → ℝ) (t : NonlinearRarefaction.Tree α) (s : ℝ)
    (S : Finset (Obs t)) :
    weight (fun a k => Real.exp (s * g a k)) t S = Real.exp (s * score g t S) := by
  exact NonlinearRarefaction.weight_exp_score g t s S

/- Theorem 5. -/
theorem exact_moment (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (s : ℝ) :
    moment ell T m t s = momentDP ell T m t s := by
  exact NonlinearRarefaction.exact_moment ell hT m t s

/- Lemma 6. -/
theorem variance_eq {β : Type*} (U : Finset β) (hU : U.Nonempty) (X : β → ℝ) :
    variance U X = average U (fun x => X x ^ 2) - (average U X) ^ 2 := by
  exact NonlinearRarefaction.variance_eq U hU X

/- Lemma 6. -/
theorem exact_variance (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    variance (samples t m) (pdOne ell T m t) =
      momentDP ell T m t 2 - (momentDP ell T m t 1) ^ 2 := by
  exact NonlinearRarefaction.exact_variance ell hT m t hm

/- Theorem 7. -/
theorem profile_le_mean (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    transformedProfile ell T m t ≤ average (samples t m) (pdOne ell T m t) := by
  exact NonlinearRarefaction.profile_le_mean ell hT m t hm

/- Theorem 7. -/
theorem profile_eq_mean_iff (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t) :
    transformedProfile ell T m t = average (samples t m) (pdOne ell T m t) ↔
      ∀ ⦃S⦄, S ∈ samples t m → ∀ ⦃R⦄, R ∈ samples t m →
        score (entropyTerm ell T m) t S = score (entropyTerm ell T m) t R := by
  exact NonlinearRarefaction.profile_eq_mean_iff ell hT m t hm

/- Theorem 7. -/
theorem profile_lt_mean (ell : α → ℝ) {T : ℝ} (hT : 0 < T) (m : ℕ)
    (t : NonlinearRarefaction.Tree α) (hm : m ≤ population t)
    (S R : Finset (Obs t)) (hS : S ∈ samples t m) (hR : R ∈ samples t m)
    (hne : score (entropyTerm ell T m) t S ≠ score (entropyTerm ell T m) t R) :
    transformedProfile ell T m t < average (samples t m) (pdOne ell T m t) := by
  exact NonlinearRarefaction.profile_lt_mean ell hT m t hm S R hS hR hne

/- Proposition 8. -/
theorem operation_bound (t : NonlinearRarefaction.Tree α) (m : ℕ) :
    operationBudget m t ≤ 4 * nodeCount t * (m + 1) ^ 2 := by
  exact NonlinearRarefaction.operation_bound t m

end NonlinearRarefactionChallenge
