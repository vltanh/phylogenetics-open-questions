module

public import IndependentSwitching.Spanning

@[expose] public section

noncomputable section
open scoped BigOperators
open Matrix

namespace IndependentSwitching

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

omit [DecidableEq S] in
@[simp] theorem gramForm_apply (c : ℝ) (x y : S → ℝ) :
    gramForm c x y = c * (x ⬝ᵥ y) := rfl

omit [Fintype A] in
@[simp] theorem symbolForm_apply (c : ℝ) (E : S → A → ℝ) (a : A) (x y : S → ℝ) :
    symbolForm c E a x y = c * (diagonalMap E a x ⬝ᵥ y) := rfl

omit [DecidableEq S] in
@[simp] theorem transitionForm_apply (c : ℝ) (P : Matrix S S ℝ) (x y : S → ℝ) :
    transitionForm c P x y = c * ((P *ᵥ x) ⬝ᵥ y) := rfl

omit [DecidableEq S] in
theorem uniformWeight_pos [Nonempty S] : 0 < uniformWeight S := by
  apply inv_pos.mpr
  exact_mod_cast Fintype.card_pos

omit [DecidableEq S] in
@[simp] theorem transition_one (M : Model S A) : M.transition *ᵥ (1 : S → ℝ) = 1 := by
  funext i
  simpa [Matrix.mulVec, dotProduct] using M.transition_sum i

omit [DecidableEq S] in
@[simp] theorem feature_nil (M : Model S A) : feature M [] = 1 := by
  simp [feature, wordVector]

@[simp] theorem feature_cons (M : Model S A) (a : A) (w : List A) :
    feature M (a :: w) = M.transition *ᵥ diagonalMap M.emission a (feature M w) := by
  unfold feature
  congr 1
  funext i
  simp [wordVector]

omit [DecidableEq S] in
theorem transition_selfAdjoint (M : Model S A) (x y : S → ℝ) :
    (M.transition *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M.transition *ᵥ y) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij : M.transition j i = M.transition i j := congrFun (congrFun M.transition_symm i) j
  rw [hij]
  ring

omit [Fintype A] in
theorem diagonal_selfAdjoint (E : S → A → ℝ) (a : A) (x y : S → ℝ) :
    diagonalMap E a x ⬝ᵥ y = x ⬝ᵥ diagonalMap E a y := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  simp only [diagonalMap_apply]
  ring

/-- Applying a prefix to an arbitrary terminal likelihood. -/
def «prefix» (M : Model S A) : List A → (S → ℝ) → (S → ℝ)
  | [], x => x
  | a :: u, x => observationMap M a («prefix» M u x)

theorem prefix_append (M : Model S A) (u v : List A) (x : S → ℝ) :
    «prefix» M (u ++ v) x = «prefix» M u («prefix» M v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [«prefix», ih]

theorem wordVector_eq_prefix (M : Model S A) (w : List A) :
    wordVector M w = «prefix» M w 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext i
    simp [wordVector, «prefix», ih]

/-- Reversibility converts an observed reversed prefix into a Euclidean pairing. -/
theorem sum_prefix_reverse (M : Model S A) (u : List A) (x : S → ℝ) :
    (∑ i, «prefix» M u.reverse x i) = feature M u ⬝ᵥ x := by
  induction u generalizing x with
  | nil => simp [«prefix», feature_nil, one_dotProduct]
  | cons a u ih =>
    rw [List.reverse_cons, prefix_append]
    change (∑ i, «prefix» M u.reverse (diagonalMap M.emission a (M.transition *ᵥ x)) i) = _
    rw [ih, ← diagonal_selfAdjoint, ← transition_selfAdjoint, feature_cons]

/-- The observable central-symbol matrix is a simultaneous diagonal form. -/
theorem word_symbol_formula (M : Model S A) (u v : List A) (a : A) :
    wordProbability M (u.reverse ++ a :: v) =
      symbolForm (uniformWeight S) M.emission a (feature M u) (feature M v) := by
  unfold wordProbability
  rw [wordVector_eq_prefix, prefix_append]
  simp only [«prefix»]
  rw [← wordVector_eq_prefix]
  change uniformWeight S * (∑ i, «prefix» M u.reverse
    (diagonalMap M.emission a (feature M v)) i) = _
  rw [sum_prefix_reverse, ← diagonal_selfAdjoint]
  rfl

/-- Summing over an unobserved central site gives a positive Gram matrix. -/
theorem word_gram_formula (M : Model S A) (u v : List A) :
    (∑ a : A, wordProbability M (u.reverse ++ a :: v)) =
      gramForm (uniformWeight S) (feature M u) (feature M v) := by
  simp only [word_symbol_formula, symbolForm_apply, gramForm_apply]
  rw [← Finset.mul_sum]
  congr 1
  simp only [dotProduct, diagonalMap_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ a : A, (M.emission i a * feature M u i) * feature M v i) =
        (∑ a : A, M.emission i a) * (feature M u i * feature M v i) := by
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = feature M u i * feature M v i := by rw [M.emission_sum, one_mul]

/-- Two unobserved central sites recover the transition bilinear form. -/
theorem word_transition_formula (M : Model S A) (u v : List A) :
    (∑ a : A, ∑ b : A, wordProbability M (u.reverse ++ a :: b :: v)) =
      transitionForm (uniformWeight S) M.transition (feature M u) (feature M v) := by
  rw [Finset.sum_comm]
  simp_rw [word_gram_formula, gramForm_apply, feature_cons]
  rw [← Finset.mul_sum]
  simp_rw [← transition_selfAdjoint]
  rw [← dotProduct_sum]
  have hs : (∑ b : A, diagonalMap M.emission b (feature M v)) = feature M v := by
    funext i
    simp only [Finset.sum_apply, diagonalMap_apply]
    rw [← Finset.sum_mul, M.emission_sum, one_mul]
  rw [hs]
  rfl

/-- `lem:moments` Equality of word laws implies equality of observable bilinear forms. -/
theorem sameWordLaw_moments {T : Type*} [Fintype T] [DecidableEq T]
    (M : Model S A) (N : Model T A) (h : SameWordLaw M N) :
    (∀ u v, gramForm (uniformWeight S) (feature M u) (feature M v) =
      gramForm (uniformWeight T) (feature N u) (feature N v)) ∧
    (∀ a u v, symbolForm (uniformWeight S) M.emission a (feature M u) (feature M v) =
      symbolForm (uniformWeight T) N.emission a (feature N u) (feature N v)) ∧
    (∀ u v, transitionForm (uniformWeight S) M.transition (feature M u) (feature M v) =
      transitionForm (uniformWeight T) N.transition (feature N u) (feature N v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    rw [← word_gram_formula, ← word_gram_formula]
    exact Finset.sum_congr rfl fun a _ => h _
  · intro a u v
    rw [← word_symbol_formula, ← word_symbol_formula]
    exact h _
  · intro u v
    rw [← word_transition_formula, ← word_transition_formula]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h _

end IndependentSwitching
