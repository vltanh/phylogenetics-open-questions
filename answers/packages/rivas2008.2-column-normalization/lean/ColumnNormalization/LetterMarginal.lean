module

public import ColumnNormalization.Deletion
public import ColumnNormalization.TreeColumns

@[expose] public noncomputable section
open scoped BigOperators Classical

namespace ColumnNormalization

variable {α β : Type*}

theorem residue_observation_mask [Fintype α] (d : ℝ) (P : α → α → ℝ)
    (hP : ∀ i, ∑ j, P i j = 1) (i : α) (b : Bool) :
    (∑ u : Option α, if u.isSome = b then residueObservation d P i u else 0) =
      survivalWeight d b := by
  cases b <;>
    simp [Fintype.sum_option, residueObservation, survivalWeight, ← Finset.mul_sum, hP]

/-- Literal sum over all root and leaf residue identities, leaving only the homology/gap mask. -/
theorem labelled_deletion_mask [Fintype α] (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ)
    (hP₁ : ∀ i, ∑ j, P₁ i j = 1) (hP₂ : ∀ i, ∑ j, P₂ i j = 1) (m : Bool × Bool) :
    labelledMaskWeight pi d₁ d₂ P₁ P₂ m = deletionSite d₁ d₂ (deletionPattern m) := by
  rcases m with ⟨b, c⟩
  unfold labelledMaskWeight labelledDeletionSite
  have heq : (fun u : Option α × Option α =>
      if deletionMask u = (b, c) then
        ∑ i, pi i * (residueObservation d₁ P₁ i u.1 * residueObservation d₂ P₂ i u.2)
      else 0) =
      (fun u => ∑ i, pi i *
        ((if u.1.isSome = b then residueObservation d₁ P₁ i u.1 else 0) *
         (if u.2.isSome = c then residueObservation d₂ P₂ i u.2 else 0))) := by
    funext u
    by_cases hu : u.1.isSome = b <;> by_cases hv : u.2.isSome = c <;>
      simp [deletionMask, Prod.mk.injEq, hu, hv]
  rw [heq, Finset.sum_comm]
  have hrow (i : α) : (∑ u : Option α × Option α, pi i *
      ((if u.1.isSome = b then residueObservation d₁ P₁ i u.1 else 0) *
       (if u.2.isSome = c then residueObservation d₂ P₂ i u.2 else 0))) =
      pi i * (survivalWeight d₁ b * survivalWeight d₂ c) := by
    rw [← Finset.mul_sum,
      sum_separable
        (fun u : Option α => if u.isSome = b then residueObservation d₁ P₁ i u else 0)
        (fun v : Option α => if v.isSome = c then residueObservation d₂ P₂ i v else 0),
      residue_observation_mask d₁ P₁ hP₁ i b, residue_observation_mask d₂ P₂ hP₂ i c]
  simp_rw [hrow]
  rw [← Finset.sum_mul, hpi, one_mul, deletion_site_independent]

/-- Column-wise finite pushforward for every word length, proved by distributivity. -/
theorem word_pushforward [Fintype α] (f : α → β) (w : α → ℝ) (n : ℕ) (y : Fin n → β) :
    (∑ x : Fin n → α, if (fun j => f (x j)) = y then ∏ j, w (x j) else 0) =
      ∏ j, ∑ a, if f a = y j then w a else 0 := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.prod_ite_zero, funext_iff]
  by_cases h : ∀ j, f (x j) = y j <;> simp [h]

/-- Hence the original-alphabet masked history law is exactly the same law used by the
one-homology counterexample, for every root length and arbitrary stochastic substitutions. -/
theorem labelled_deletion_mask_word [Fintype α] (pi : α → ℝ) (hpi : (∑ i, pi i) = 1)
    (d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ)
    (hP₁ : ∀ i, ∑ j, P₁ i j = 1) (hP₂ : ∀ i, ∑ j, P₂ i j = 1)
    (n : ℕ) (y : Fin n → Bool × Bool) :
    (∑ x : Fin n → (Option α × Option α),
      if (fun j => deletionMask (x j)) = y then
        ∏ j, labelledDeletionSite pi d₁ d₂ P₁ P₂ (x j) else 0) =
      ∏ j, deletionSite d₁ d₂ (deletionPattern (y j)) := by
  convert word_pushforward (@deletionMask α) (labelledDeletionSite pi d₁ d₂ P₁ P₂) n y using 1
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : (fun j => deletionMask (x j)) = y <;> simp [h]
  · apply Finset.prod_congr rfl
    intro j _
    refine (labelled_deletion_mask pi hpi d₁ d₂ P₁ P₂ hP₁ hP₂ (y j)).symm.trans ?_
    unfold labelledMaskWeight
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : deletionMask a = y j <;> simp [h]

theorem labelled_deletion_geometric_word [Fintype α] (pi : α → ℝ)
    (hpi : (∑ i, pi i) = 1) (p d₁ d₂ : ℝ) (P₁ P₂ : α → α → ℝ)
    (hP₁ : ∀ i, ∑ j, P₁ i j = 1) (hP₂ : ∀ i, ∑ j, P₂ i j = 1)
    (n : ℕ) (y : Fin n → Bool × Bool) :
    ((1 - p) * p ^ n) *
      (∑ x : Fin n → (Option α × Option α),
        if (fun j => deletionMask (x j)) = y then
          ∏ j, labelledDeletionSite pi d₁ d₂ P₁ P₂ (x j) else 0) =
      wordLaw (1 - p) (fun u => p * deletionSite d₁ d₂ u)
        (List.ofFn (fun j => deletionPattern (y j))) := by
  rw [labelled_deletion_mask_word pi hpi d₁ d₂ P₁ P₂ hP₁ hP₂ n y,
    wordLaw, wordWeight_scale, List.length_ofFn]
  simp only [wordWeight, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  ring

end ColumnNormalization
