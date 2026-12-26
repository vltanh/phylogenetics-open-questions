module
public import IndelMoments.Defs

@[expose] public section

namespace IndelMoments

noncomputable section

open scoped BigOperators

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

theorem bernoulli_mass (p : ℝ) : (∑ b : Bool, bernoulli p b) = 1 := by
  simp [bernoulli]

theorem bernoulli_sign (p : ℝ) :
    (∑ b : Bool, bernoulli p b * sign b) = 2 * p - 1 := by
  simp [bernoulli, sign, Fintype.sum_bool]; ring

theorem average_congr {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    {f g : (I → Bool) → ℝ} (h : ∀ x, f x = g x) : average p f = average p g := by
  unfold average
  exact Finset.sum_congr rfl (fun x _ => congrArg (fun t => productWeight p x * t) (h x))

theorem average_add {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (f g : (I → Bool) → ℝ) :
    average p (fun x => f x + g x) = average p f + average p g := by
  simp [average, mul_add, Finset.sum_add_distrib]

theorem average_sum {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    (p : I → ℝ) (f : A → (I → Bool) → ℝ) :
    average p (fun x => ∑ a, f a x) = ∑ a, average p (f a) := by
  simp only [average, Finset.mul_sum]
  exact Finset.sum_comm

theorem average_mul_const {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (f : (I → Bool) → ℝ) (c : ℝ) :
    average p (fun x => f x * c) = average p f * c := by
  simp only [average, ← mul_assoc, Finset.sum_mul]

theorem average_const_mul {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (f : (I → Bool) → ℝ) (c : ℝ) :
    average p (fun x => c * f x) = c * average p f := by
  simpa only [mul_comm] using average_mul_const p f c

/-- Finite independence, proved directly from the product mass. -/
theorem average_product {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (f : I → Bool → ℝ) :
    average p (fun x => ∏ i, f i (x i)) =
      ∏ i, ∑ b : Bool, bernoulli (p i) b * f i b := by
  classical
  unfold average productWeight
  simp_rw [← Finset.prod_mul_distrib]
  simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun i b => bernoulli (p i) b * f i b))

theorem average_const {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (c : ℝ) : average p (fun _ => c) = c := by
  have h := average_product p (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, bernoulli_mass] at h
  simpa only [one_mul] using (average_mul_const p (fun _ => 1) c).trans (by rw [h]; ring)

theorem average_character {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (S : Finset I) :
    average p (character S) = ∏ i ∈ S, (2 * p i - 1) := by
  classical
  have heq : ∀ x, character S x = ∏ i, if i ∈ S then sign (x i) else 1 := by
    intro x
    simpa only [character] using (Finset.prod_ite_mem_eq S (fun i => sign (x i))).symm
  rw [average_congr p heq, average_product p (fun i b => if i ∈ S then sign b else 1)]
  simp only [← Finset.prod_ite_mem_eq S (fun i => 2 * p i - 1)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simpa only [hi,ite_true] using bernoulli_sign (p i)
  · simpa only [hi,ite_false,mul_one] using bernoulli_mass (p i)

theorem uniform_character {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) :
    average (fun _ : I => (1 : ℝ) / 2) (character S) = if S = ∅ then 1 else 0 := by
  rw [average_character]
  by_cases h : S = ∅
  · simp [h]
  · have hn : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    norm_num [h, Finset.prod_const, hn.ne']

/-- Orthogonality over a genuine finite uniform sequence space. -/
theorem walsh_orthogonality {I : Type*} [Fintype I] [DecidableEq I]
    (S T : Finset I) :
    average (fun _ : I => (1 : ℝ) / 2)
      (fun x => character S x * character T x) = if S = T then 1 else 0 := by
  classical
  have hfactor : ∀ x, character S x * character T x =
      ∏ i, (if i ∈ S then sign (x i) else 1) *
        (if i ∈ T then sign (x i) else 1) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]
    rfl
  rw [average_congr _ hfactor, average_product (fun _ : I => (1 : ℝ)/2)
    (fun i b => (if i ∈ S then sign b else 1)*(if i ∈ T then sign b else 1))]
  have hone : ∀ i, (∑ b : Bool, bernoulli (1 / 2) b *
      ((if i ∈ S then sign b else 1) * (if i ∈ T then sign b else 1))) =
      if (i ∈ S ↔ i ∈ T) then (1 : ℝ) else 0 := by
    intro i
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
      norm_num [hs, ht, Fintype.sum_bool, bernoulli, sign]
  simp_rw [hone]
  by_cases h : S = T
  · simp [h]
  · have hw : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra hc
      push_neg at hc
      exact h (Finset.ext hc)
    obtain ⟨i, hi⟩ := hw
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem mutation_character {I : Type*} [Fintype I] [DecidableEq I]
    (rho : ℝ) (S : Finset I) :
    average (fun _ : I => (1 + rho) / 2) (character S) = rho ^ S.card := by
  rw [average_character]
  have h : 2 * ((1 + rho) / 2) - 1 = rho := by ring
  simp only [h, Finset.prod_const]

/-- The local sequence-to-statistic bridge. Inserted signs and unmatched original
signs are integrated out; no asserted homology covariance is assumed. -/
theorem window_cross_moment {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (rho : ℝ) (S : Finset I) (W : Window I J) :
    letterAverage rho (fun x e z => character S x * windowSignal W x e z) =
      if S = W.original ∧ W.inserted = ∅ then rho ^ S.card else 0 := by
  unfold letterAverage windowSignal
  have h : ∀ x e z, character S x *
      (character W.original x * character W.original e * character W.inserted z) =
      (character S x * character W.original x) *
        (character W.original e * character W.inserted z) := by intros; ring
  simp_rw [h, average_const_mul, average_mul_const,
    uniform_character, mutation_character, walsh_orthogonality]
  by_cases hs : S = W.original <;> by_cases hz : W.inserted = ∅ <;> simp [hs, hz]

/-- Every deterministic collection of observed windows, including all overlapping
windows of an indel output, has this exact conditional cross-moment. -/
theorem conditional_cross_moment {A B I J : Type*}
    [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (rho : ℝ) (a : A → Finset I) (b : B → Window I J) (weight : B → ℝ) :
    letterAverage rho (fun x e z => sourceSignal a x * targetSignal b weight x e z) =
      ∑ i, ∑ j, weight j *
        (if a i = (b j).original ∧ (b j).inserted = ∅ then rho ^ (a i).card else 0) := by
  unfold sourceSignal targetSignal
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  unfold letterAverage
  simp_rw [average_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : ∀ x e z, character (a i) x * (weight j * windowSignal (b j) x e z) =
      weight j * (character (a i) x * windowSignal (b j) x e z) := by intros; ring
  simp_rw [h, average_const_mul]
  simpa only [letterAverage,average_const_mul] using
    congrArg (fun v => weight j * v) (window_cross_moment rho (a i) (b j))

/-- The signal can be evaluated from a k-mer count vector alone. -/
theorem count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (words : A → Fin k → Bool) :
    countContrast words = ∑ a, ∏ j, sign (words a j) := by
  classical
  unfold countContrast wordCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem weighted_count_contrast_eq {A : Type*} [Fintype A] {k : ℕ}
    (weight : A → ℝ) (words : A → Fin k → Bool) :
    weightedCountContrast weight words = ∑ a, weight a * ∏ j, sign (words a j) := by
  classical
  unfold weightedCountContrast weightedWordCount
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

end

end IndelMoments
