import MultiSpam.Graph

namespace MultiSpam

open scoped BigOperators
open Classical

noncomputable section

theorem iid_weight_nonneg {I X : Type*} [Fintype I]
    (p : X → ℝ) (hp : ∀ z, 0 ≤ p z) (x : I → X) : 0 ≤ iidWeight p x := by
  exact Finset.prod_nonneg (fun i _ => hp (x i))

theorem iid_weight_total {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) : ∑ x : I → X, iidWeight p x = 1 := by
  classical
  unfold iidWeight
  rw [← Fintype.prod_sum]
  simp [hp]

theorem iid_weight_split {I X : Type*} [Fintype I] (p : X → ℝ)
    (x : I → X) (i : I) :
    iidWeight p x = p (x i) * iidWeight p (fun j : {j // j ≠ i} => x j) := by
  classical
  have h := Fintype.prod_subtype_mul_prod_subtype (fun j : I => j = i) (fun j => p (x j))
  unfold iidWeight
  rw [← h]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [Finset.prod_eq_single (⟨i, rfl⟩ : {j : I // j = i})]
    · intro j _ hne
      exact (hne (Subsingleton.elim _ _)).elim
    · intro h
      apply False.elim
      apply h
      simp only [Finset.mem_univ]
  · exact Fintype.prod_equiv (Equiv.refl _) _ _ (fun _ => rfl)

/-- Reindexing the finite product law separates the selected coordinate. -/
theorem coordinate_sum_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (i : I) (B : ({j : I // j ≠ i} → X) → Prop) (φ : X → ℝ) :
    rawMean (I := I) p (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * (∑ y : {j : I // j ≠ i} → X, iidWeight p y * indicator (B y)) := by
  classical
  calc
    _ = ∑ w : X × ({j : I // j ≠ i} → X),
        (p w.1 * φ w.1) * (iidWeight p w.2 * indicator (B w.2)) := by
      unfold rawMean
      apply Fintype.sum_equiv (Equiv.funSplitAt i X)
      intro x
      change iidWeight p x * (indicator (B (fun j => x j)) * φ (x i)) =
        (p (x i) * φ (x i)) *
          (iidWeight p (fun j : {j : I // j ≠ i} => x j) * indicator (B (fun j => x j)))
      rw [iid_weight_split p x i]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      rfl

theorem coordinate_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) (i : I)
    (B : ({j : I // j ≠ i} → X) → Prop) (φ : X → ℝ) :
    rawMean (I := I) p (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * rawMean (I := I) p (fun x => indicator (B (fun j => x j))) := by
  have h := coordinate_sum_factor p i B (fun _ => 1)
  have hrest : rawMean (I := I) p (fun x => indicator (B (fun j => x j))) =
      ∑ y : {j : I // j ≠ i} → X, iidWeight p y * indicator (B y) := by
    simpa [siteMean, hp] using h
  rw [coordinate_sum_factor, hrest]

theorem selected_coordinate_factor {I X : Type*} [Fintype I] [Fintype X]
    (p : X → ℝ) (hp : ∑ z, p z = 1) (i : I)
    (A : (I → X) → Prop) (B : ({j : I // j ≠ i} → X) → Prop)
    (hBA : ∀ x, B (fun j => x j) → A x) (φ : X → ℝ) :
    selectedMean p A (fun x => indicator (B (fun j => x j)) * φ (x i)) =
      siteMean p φ * selectedMean p A (fun x => indicator (B (fun j => x j))) := by
  classical
  have pointwise (x : I → X) :
      (if A x then (1 : ℝ) else 0) * indicator (B (fun j => x j)) =
        indicator (B (fun j => x j)) := by
    by_cases h : B (fun j => x j)
    · simp [indicator, h, hBA x h]
    · simp [indicator, h]
  have hnum := coordinate_factor p hp i B φ
  unfold rawMean at hnum
  unfold selectedMean
  have hn : (∑ x : I → X, iidWeight p x * (if A x then 1 else 0) *
      (indicator (B (fun j => x j)) * φ (x i))) =
      ∑ x : I → X, iidWeight p x * (indicator (B (fun j => x j)) * φ (x i)) := by
    apply Finset.sum_congr rfl
    intro x _
    calc
      _ = iidWeight p x * (((if A x then 1 else 0) *
          indicator (B (fun j => x j))) * φ (x i)) := by ring
      _ = _ := by rw [pointwise]
  have hd : (∑ x : I → X, iidWeight p x * (if A x then 1 else 0) *
      indicator (B (fun j => x j))) =
      ∑ x : I → X, iidWeight p x * indicator (B (fun j => x j)) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_assoc, pointwise]
  rw [hn, hd, hnum]
  ring

theorem selected_mean_sum {I X J : Type*} [Fintype I] [Fintype X] [Fintype J]
    (p : X → ℝ) (A : (I → X) → Prop) (f : J → (I → X) → ℝ) :
    selectedMean p A (fun x => ∑ j, f j x) = ∑ j, selectedMean p A (f j) := by
  unfold selectedMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

theorem block_score_split {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (offset : V → V → ℤ) (x : I → V → S) (i : I) (a b : V) :
    blockScore s offset x a b = remainder s offset x i a b + s (x i a) (x i b) := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun j : I => j = i)
    (fun j => s (x j a) (x j b))
  unfold blockScore remainder
  rw [← h, add_assoc (offset a b), add_comm _ (s (x i a) (x i b))]
  apply congrArg (offset a b + ·)
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single (⟨i, rfl⟩ : {j : I // j = i})]
    · intro j _ hne
      exact (hne (Subsingleton.elim _ _)).elim
    · intro h
      apply False.elim
      apply h
      simp only [Finset.mem_univ]
  · exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)

theorem remainder_symmetric {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (hs : ∀ a b, s a b = s b a)
    (offset : V → V → ℤ) (ho : ∀ a b, offset a b = offset b a)
    (x : I → V → S) (i : I) (a b : V) :
    remainder s offset x i a b = remainder s offset x i b a := by
  unfold remainder
  rw [ho a b]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact hs _ _

theorem keep_implies_acceptance {I V S : Type*} [Fintype I]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (x : I → V → S) (i : I) :
    keep s minimum t offset x i → blockAccepts s t offset x := by
  rintro ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro b hba
  rw [block_score_split s offset x i]
  have h := ha b hba
  have hl := lower (x i a) (x i b)
  omega

/-- Direct observable bridge: the postfilter is computed from actual block columns,
    and the probability law is the explicit iid product on those same columns. -/
theorem selected_keep_coordinate {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (i : I) (φ : (V → S) → ℝ) :
    selectedMean (I := I) p (blockAccepts s t offset)
      (fun x => indicator (keep s minimum t offset x i) * φ (x i)) =
    siteMean p φ * selectedMean (I := I) p (blockAccepts s t offset)
      (fun x => indicator (keep s minimum t offset x i)) := by
  apply selected_coordinate_factor p hp i (blockAccepts s t offset)
    (fun y => safeMargin minimum t (fun a b => offset a b + ∑ j, s (y j a) (y j b)))
  intro x hx
  exact keep_implies_acceptance s minimum t lower offset x i hx

theorem selected_keep_pooled {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (φ : (V → S) → ℝ) :
    selectedMean (I := I) p (blockAccepts s t offset) (retained (keep s minimum t offset) φ) =
      siteMean p φ * selectedMean (I := I) p (blockAccepts s t offset)
        (retained (keep s minimum t offset) (fun _ => 1)) := by
  unfold retained
  rw [selected_mean_sum, selected_mean_sum]
  simp only [mul_one]
  simp_rw [selected_keep_coordinate s minimum t lower offset p hp]
  exact (Finset.mul_sum _ _ _).symm

theorem pooled_recovery {I V S : Type*}
    [Fintype I] [Fintype V] [Fintype S]
    (s : S → S → ℤ) (minimum t : ℤ) (lower : ∀ a b, minimum ≤ s a b)
    (offset : V → V → ℤ) (p : (V → S) → ℝ) (hp : ∑ z, p z = 1)
    (φ : (V → S) → ℝ)
    (hden : selectedMean (I := I) p (blockAccepts s t offset)
      (retained (keep s minimum t offset) (fun _ => 1)) ≠ 0) :
    selectedMean (I := I) p (blockAccepts s t offset) (retained (keep s minimum t offset) φ) /
      selectedMean (I := I) p (blockAccepts s t offset)
        (retained (keep s minimum t offset) (fun _ => 1)) = siteMean p φ := by
  rw [selected_keep_pooled s minimum t lower offset p hp φ]
  exact mul_div_cancel_right₀ _ hden

end
end MultiSpam
